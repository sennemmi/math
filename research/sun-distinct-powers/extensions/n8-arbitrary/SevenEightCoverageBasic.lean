import SevenEightTriangleRoot
import r78_fan_triangle
import r78_gate
import r78_sound_image
import r78_sound_score

namespace SunDistinctPowers.EightLocal
open SimpleGraph R78

def r78BaseTwo {d : ℕ} (hmin : 9 < d.minFac) : (ZMod d)ˣ :=
  ZMod.unitOfCoprime 2 (Nat.coprime_of_lt_minFac (by decide) (by omega)).symm

theorem r78BaseTwo_val {d : ℕ} (hmin : 9<d.minFac) :
    (r78BaseTwo hmin : ZMod d) = 2 := ZMod.coe_unitOfCoprime _ _

private theorem r78BasicMixed_gt64 {d : ℕ} (hd : 1<d) (hmin : 9<d.minFac)
    (hpp : ¬ PositivePrimePower d) : 64<d := by
  have hn : ¬ d.Prime := by
    intro hp
    exact hpp ⟨d,0,hp,hmin.trans_le (Nat.minFac_le (by omega)),by simp⟩
  have hs := Nat.minFac_sq_le_self (by omega : 0<d) hn
  have hh : 10*10 ≤ d.minFac*d.minFac := Nat.mul_le_mul (by omega) (by omega)
  rw [pow_two] at hs
  omega

abbrev R78BadDoublingBound (m d : ℕ) (T : (ZMod d)ˣ) : Prop :=
  ∀ (x : Fin m → (ZMod d)ˣ) (hx : Function.Injective x)
    [DecidableRel (doublingGraph T x).Adj],
    (¬ ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => residueCell x i (σ i))) →
      m=8 → (doublingGraph T x).edgeFinset.card ≤ 5

theorem r78_seven_no_doubling_premise {d : ℕ} (T : (ZMod d)ˣ) :
    R78BadDoublingBound 7 d T := by
  intro x hx inst hn h
  exact (by decide : ¬ ((7:ℕ)=8)) h |>.elim

theorem r78_mixed_failure_is_candidate_basic {m d : ℕ} (hw : m=7 ∨ m=8) (hd : 1<d)
    (hmin : 9<d.minFac) (hpp : ¬ PositivePrimePower d)
    (bound : R78BadDoublingBound m d (r78BaseTwo hmin))
    (x : Fin m → (ZMod d)ˣ) (hx : Function.Injective x)
    (hn : ¬ ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => residueCell x i (σ i))) :
    d ∈ r78Candidates m := by
  classical
  let T := r78BaseTwo hmin
  have hT : (T : ZMod d) = 2 := r78BaseTwo_val hmin
  have hd64 := r78BasicMixed_gt64 hd hmin hpp
  obtain ⟨I,J,u,p,_,hlen,hIJ,hbad,_,_⟩ :=
    r78_bad_matching_triangle hw hd64 hmin x hx T hT
      (bound x hx hn) hn
  exact r78CandidateOfTriangle hw hd hmin hpp x I J hIJ p hlen.le hbad

theorem r78_discharge_table_basic (t : Tab) (Seeds : List (List ℕ))
    (hw : t.m=7 ∨ t.m=8) (hd : 64<t.d) (hmin : 9<t.d.minFac)
    (hpp : ¬ PositivePrimePower t.d)
    (hdata : ∀ r<t.d, CellOK t r)
    (htri : ∀ x∈pos t, ∀ y∈pos t, triAt t Seeds x y = true)
    (hbag : r78_tabBagOK t = true) (hiv : r78_ivOK t = true)
    (hcert : ∀ (B : Finset Nat), B.card=t.m → (∀ b∈B,b<t.d) →
       2*(t.m*(t.m-1)) ≤ directedScore (r78_valPair t) B+2*r78_correction t.m →
       ∀ A∈Seeds, A.toFinset ⊆ B → False)
    (bound : R78BadDoublingBound t.m t.d (r78BaseTwo hmin)) :
    ConsecutiveUnitMatching t.d t.m := by
  classical
  letI : NeZero t.d := ⟨by omega⟩
  intro x hx
  change ∃ σ : Equiv.Perm (Fin t.m), Function.Injective (fun i => residueCell x i (σ i))
  by_contra hn
  let T := r78BaseTwo hmin
  have hT : (T : ZMod t.d)=2 := r78BaseTwo_val hmin
  have h5 : t.m=8 → (doublingGraph T x).edgeFinset.card ≤ 5 := bound x hx hn
  obtain ⟨I,J,u,p,_,hlen,hIJ,hbad,_,hHigh⟩ :=
    r78_bad_matching_triangle hw hd hmin x hx T hT h5 hn
  obtain ⟨z,A,hA,hsub⟩ := triangle_walk_hits_root hd (by omega) hmin hdata htri x hx I J hIJ p hlen hbad
  let y (i : Fin t.m) := x i * (x z)⁻¹
  have hy : Function.Injective y := fun _ _ h => hx (mul_right_cancel h)
  have he (i a : Fin t.m) :
      residueCell y i a = residueCell x i a * ((x z)⁻¹ : (ZMod t.d)ˣ) := by
    simp [residueCell,y,Units.val_mul,mul_assoc]
  have hrel (i j a b : Fin t.m) :
      residueCell y i a = residueCell y j b ↔ residueCell x i a = residueCell x j b := by
    rw [he,he]
    constructor
    · intro h
      have hh := congrArg (fun w : ZMod t.d => w * (x z : ZMod t.d)) h
      simpa [mul_assoc,← Units.val_mul] using hh
    · intro h
      rw [h]
  have hny : ¬ ∃ σ : Equiv.Perm (Fin t.m), Function.Injective (fun i => residueCell y i (σ i)) := by
    rintro ⟨σ,hσ⟩
    exact hn ⟨σ,fun _ _ h => hσ ((hrel _ _ _ _).mpr h)⟩
  have hE : collisionEvents (residueCell y) = collisionEvents (residueCell x) := by
    ext ⟨i,j,a,b⟩
    simp [collisionEvents,hrel]
  let B := Finset.univ.image (fun i => (y i : ZMod t.d).val)
  have hval : Function.Injective (fun i => (y i : ZMod t.d).val) :=
    fun _ _ h => hy (Units.val_injective (ZMod.val_injective _ h))
  have hB : B.card=t.m := by simp [B,Finset.card_image_of_injective _ hval]
  have hBl (b : ℕ) (hb : b∈B) : b<t.d := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact ZMod.val_lt _
  have hcap := r78_capped_score hw hd hmin y hy T hT
    (bound y hy hny)
  rw [hE,← r78_image_score t hbag hiv (by omega) (by omega) y hy] at hcap
  have hb : 2*(t.m*(t.m-1)) ≤ directedScore (r78_valPair t) B+2*r78_correction t.m :=
    (Nat.mul_le_mul_left 2 hHigh).trans hcap
  rw [qv_image_eq] at hsub
  exact hcert B hB hBl hb A hA hsub

#print axioms r78_mixed_failure_is_candidate_basic
#print axioms r78_discharge_table_basic
end SunDistinctPowers.EightLocal
