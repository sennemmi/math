import EightWeightProductList
import EightFiniteCoverage

namespace SunDistinctPowers.EightLocal
open SimpleGraph

attribute [local irreducible] weightProducts

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def r78Candidates (m : ℕ) : List ℕ :=
  if m = 7 then [143,187,209,221,247,253,319,323,341]
  else [143,187,209,221,247,253,299,319,323,341,377,391,403,407,437]

private def r78Eligible (d : ℕ) : Bool :=
  decide (Nat.Coprime d 210) &&
    (List.range' 10 13).any (fun p => decide (d % p = 0 ∧ p*p < d))

private theorem r78Eligible_true {d : ℕ}
    (hd : 1 < d) (hupper : d < 512) (hmin : 9 < d.minFac)
    (hpp : ¬ PositivePrimePower d) : r78Eligible d = true := by
  have hPrime : ¬ d.Prime := by
    intro hp
    have hp9 : 9 < d := hmin.trans_le (Nat.minFac_le (by omega))
    exact hpp ⟨d, 0, hp, hp9, by simp⟩
  have hs := Nat.minFac_sq_le_self (by omega : 0 < d) hPrime
  rw [pow_two] at hs
  have hs' : d.minFac*d.minFac < d := by
    by_contra! hh
    have he : d = d.minFac^2 := by rw [pow_two]; omega
    exact hpp ⟨d.minFac, 1, Nat.minFac_prime (by omega), hmin, he⟩
  have hp22 : d.minFac ≤ 22 := by
    by_contra! hh
    have h23 : 23 ≤ d.minFac := by omega
    have hsq := Nat.mul_le_mul h23 h23
    omega
  have hcop (a : ℕ) (ha : 0 < a) (hab : a ≤ 9) : Nat.Coprime d a :=
    Nat.coprime_of_lt_minFac ha.ne' (by omega)
  have hc : Nat.Coprime d 210 := by
    change Nat.Coprime d (2*3*5*7)
    exact (((hcop 2 (by decide) (by decide)).mul_right
      (hcop 3 (by decide) (by decide))).mul_right
        (hcop 5 (by decide) (by decide))).mul_right (hcop 7 (by decide) (by decide))
  unfold r78Eligible
  simp only [Bool.and_eq_true]
  exact ⟨decide_eq_true hc, List.any_eq_true.mpr ⟨d.minFac,
    List.mem_range'.mpr ⟨d.minFac-10, by omega, by omega⟩,
    decide_eq_true ⟨Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd d), hs'⟩⟩⟩

private theorem r78MapNodup_injOn {α β : Type*} (f : α → β) (l : List α)
    (hn : (l.map f).Nodup) : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a=b := by
  induction l with
  | nil => simp
  | cons u l ih =>
    obtain ⟨hu,hl⟩ := List.nodup_cons.mp hn
    intro a ha b hb he
    rcases List.mem_cons.mp ha with rfl|haTail
    · rcases List.mem_cons.mp hb with rfl|hbTail
      · rfl
      · exact (hu (List.mem_map.mpr ⟨b,hbTail,he.symm⟩)).elim
    · rcases List.mem_cons.mp hb with rfl|hbTail
      · exact (hu (List.mem_map.mpr ⟨a,haTail,he⟩)).elim
      · exact ih hl a haTail b hbTail he

private def r78Block (m lo len : ℕ) : Bool :=
  let P := weightProductsList m 3
  let L := r78Candidates m
  (List.range' lo len).all fun d =>
      !r78Eligible d || L.contains d || decide ((P.map fun p => p % d).Nodup)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem r78Block_seven : r78Block 7 0 343 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem r78Block_eight_lo : r78Block 8 0 256 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem r78Block_eight_hi : r78Block 8 256 256 = true := by decide +kernel

private theorem r78Block_sound {m lo len d : ℕ}
    (h : r78Block m lo len = true) (hlo : lo ≤ d) (hhi : d < lo+len)
    (he : r78Eligible d = true) :
    d ∈ r78Candidates m ∨ ((weightProductsList m 3).map (fun p => p % d)).Nodup := by
  unfold r78Block at h
  have h' := List.all_eq_true.mp h d (List.mem_range'.mpr ⟨d-lo,by omega,by omega⟩)
  simpa [he, List.contains_iff_mem] using h'

private theorem r78ProductsLe {m a : ℕ}
    (hm : m = 7 ∨ m = 8) (ha : a ∈ weightProducts m 3) : a ≤ m^3 := by
  have h₇ : (weightProductsList 7 3).all (fun n => decide (n ≤ 7^3)) = true := by decide +kernel
  have h₈ : (weightProductsList 8 3).all (fun n => decide (n ≤ 8^3)) = true := by decide +kernel
  rcases hm with rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp h₇ a ((@mem_weightProductsList 7 3 a).mpr ha))
  · exact of_decide_eq_true (List.all_eq_true.mp h₈ a ((@mem_weightProductsList 8 3 a).mpr ha))

private theorem r78ProductSevenNZ : 0 ∉ weightProductsList 7 3 := by decide +kernel
private theorem r78ProductEightNZ : 0 ∉ weightProductsList 8 3 := by decide +kernel

theorem r78CandidateOfProducts {m d a b : ℕ}
    (hm : m = 7 ∨ m = 8) (hd : 1 < d) (hmin : 9 < d.minFac)
    (hpp : ¬ PositivePrimePower d)
    (ha : a ∈ weightProducts m 3) (hb : b ∈ weightProducts m 3)
    (hlt : b < a) (hv : d ∣ a-b) : d ∈ r78Candidates m := by
  have hA := r78ProductsLe hm ha
  have hB : 0 < b := by
    by_contra hz
    have hz' : b = 0 := by omega
    subst b
    rcases hm with rfl | rfl
    · exact r78ProductSevenNZ ((@mem_weightProductsList 7 3 0).mpr hb)
    · exact r78ProductEightNZ ((@mem_weightProductsList 8 3 0).mpr hb)
  have hR := Nat.le_of_dvd (by omega : 0 < a-b) hv
  have hU : d < m^3 := by omega
  have h512 : d < 512 := by
    rcases hm with rfl|rfl
    · have hs : d < 343 := by simpa using hU
      omega
    · simpa using hU
  have he := r78Eligible_true hd h512 hmin hpp
  have hres : d ∈ r78Candidates m ∨
      ((weightProductsList m 3).map (fun p => p % d)).Nodup := by
    rcases hm with rfl|rfl
    · exact r78Block_sound r78Block_seven (by omega) (by omega) he
    · by_cases hsmall : d < 256
      · exact r78Block_sound r78Block_eight_lo (by omega) (by omega) he
      · exact r78Block_sound r78Block_eight_hi (by omega) (by omega) he
  rcases hres with hm'|hn
  · exact hm'
  have hmod : a ≡ b [MOD d] := ((Nat.modEq_iff_dvd' (by omega : b ≤ a)).mpr hv).symm
  have hh := r78MapNodup_injOn (fun p => p % d) _ hn a ((@mem_weightProductsList m 3 a).mpr ha)
      b ((@mem_weightProductsList m 3 b).mpr hb) hmod
  exact (hlt.ne hh.symm).elim

theorem r78CandidateOfTriangle {m d : ℕ}
    (hm : m = 7 ∨ m = 8) (hd : 1 < d) (hmin : 9 < d.minFac)
    (hpp : ¬ PositivePrimePower d) (x : Fin m → (ZMod d)ˣ)
    (I J : Fin m → Fin m → Fin m)
    (hIJ : ∀ a b, (residueGraph x).Adj a b → residueCell x (I a b) a = residueCell x (J a b) b)
    {u : Fin m} (p : (residueGraph x).Walk u u) (hlen : p.length ≤ 3)
    (hne : walkNumerator (fun a b => weight (I a b)) p ≠
      walkNumerator (fun a b => weight (J a b)) p) : d ∈ r78Candidates m := by
  let N (a b : Fin m) := weight (I a b)
  let D (a b : Fin m) := weight (J a b)
  have hh (i : Fin m) : 1 ≤ weight i ∧ weight i ≤ m := by
    unfold weight
    have := i.isLt
    omega
  have ha := walkNumerator_mem_weightProducts (by omega) N (fun a b _ => hh (I a b)) p hlen
  have hb := walkNumerator_mem_weightProducts (by omega) D (fun a b _ => hh (J a b)) p hlen
  have ht := walk_telescopes N D x hIJ p
  have hc : (walkNumerator N p : ZMod d) = (walkNumerator D p : ZMod d) := by
    have he := congrArg (fun z : ZMod d => z * ((x u)⁻¹ : (ZMod d)ˣ)) ht
    simpa [mul_assoc,← Units.val_mul] using he
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact r78CandidateOfProducts hm hd hmin hpp hb ha hlt hmod.dvd'
  · exact r78CandidateOfProducts hm hd hmin hpp ha hb hlt hmod.symm.dvd'

#print axioms r78CandidateOfProducts
#print axioms r78CandidateOfTriangle
end SunDistinctPowers.EightLocal
