import EightCycleCounting

namespace SunDistinctPowers.EightLocal
open SimpleGraph

section Walk
variable {V : Type*} {G : SimpleGraph V}
variable (N D : V → V → ℕ)

def walkNumerator : {u v : V} → G.Walk u v → ℕ
  | _, _, .nil => 1
  | u, _, @Walk.cons _ _ _ v _ _ p => N u v * walkNumerator p

theorem walkNumerator_pos (h : ∀ u v, G.Adj u v → 0 < N u v) {u v}
    (p : G.Walk u v) : 0 < walkNumerator N p := by
  induction p with
  | nil => simp [walkNumerator]
  | cons e p ih => exact Nat.mul_pos (h _ _ e) ih

theorem walkNumerator_le {C : ℕ} (h : ∀ u v, G.Adj u v → N u v ≤ C) {u v}
    (p : G.Walk u v) : walkNumerator N p ≤ C^p.length := by
  induction p with
  | nil => simp [walkNumerator]
  | cons e p ih =>
    rw [Walk.length_cons,pow_succ']
    exact Nat.mul_le_mul (h _ _ e) ih

theorem walkGain_as_fraction (g : V → V → ℚˣ)
    (h : ∀ u v, G.Adj u v → (g u v : ℚ) = (N u v : ℚ) / (D u v : ℚ)) {u v}
    (p : G.Walk u v) :
    ((walkGain g p : ℚˣ) : ℚ) = (walkNumerator N p : ℚ) / (walkNumerator D p : ℚ) := by
  induction p with
  | nil => simp [walkNumerator]
  | cons e p ih =>
    simp only [walkGain_cons, Units.val_mul,h _ _ e,ih,walkNumerator,Nat.cast_mul]
    rw [div_mul_div_comm]

theorem walk_telescopes {d : ℕ} (x : V → (ZMod d)ˣ)
    (h : ∀ u v, G.Adj u v → (N u v : ZMod d) * x u = (D u v : ZMod d) * x v)
    {u v} (p : G.Walk u v) :
    (walkNumerator N p : ZMod d) * x u = (walkNumerator D p : ZMod d) * x v := by
  induction p with
  | nil => simp [walkNumerator]
  | @cons u v w e p ih =>
    simp only [walkNumerator,Nat.cast_mul]
    calc
      (N u v : ZMod d) * (walkNumerator N p : ZMod d) * x u =
          (walkNumerator N p : ZMod d) * ((N u v : ZMod d) * x u) := by ac_rfl
      _ = (walkNumerator N p : ZMod d) * ((D u v : ZMod d) * x v) := by rw [h _ _ e]
      _ = (D u v : ZMod d) * ((walkNumerator N p : ZMod d) * x v) := by ac_rfl
      _ = (D u v : ZMod d) * (walkNumerator D p : ZMod d) * x w := by rw [ih,mul_assoc]

theorem walk_gain_one_if_short {d B C : ℕ} (hd : C^B < d) (hC : 0 < C)
    (x : V → (ZMod d)ˣ) (g : V → V → ℚˣ)
    (hN : ∀ u v, G.Adj u v → N u v ≤ C)
    (hD : ∀ u v, G.Adj u v → 0 < D u v ∧ D u v ≤ C)
    (hg : ∀ u v, G.Adj u v → (g u v : ℚ) = (N u v : ℚ) / (D u v : ℚ))
    (h : ∀ u v, G.Adj u v → (N u v : ZMod d) * x u = (D u v : ZMod d) * x v)
    {u} (p : G.Walk u u) (hp : p.length ≤ B) : walkGain g p = 1 := by
  have ht := walk_telescopes N D x h p
  have hc : (walkNumerator N p : ZMod d) = (walkNumerator D p : ZMod d) := by
    have hh := congrArg (fun z : ZMod d => z * ((x u)⁻¹ : (ZMod d)ˣ)) ht
    simpa [mul_assoc,← Units.val_mul] using hh
  have hb : C^p.length ≤ C^B := Nat.pow_le_pow_right hC hp
  have hA := ((walkNumerator_le N hN p).trans hb).trans_lt hd
  have hB := ((walkNumerator_le D (fun u v e => (hD u v e).2) p).trans hb).trans_lt hd
  have he : walkNumerator N p = walkNumerator D p := by
    simpa only [ZMod.val_natCast_of_lt hA,ZMod.val_natCast_of_lt hB] using congrArg ZMod.val hc
  apply Units.val_injective
  rw [walkGain_as_fraction N D g hg p,he]
  exact div_self (by exact_mod_cast (walkNumerator_pos D (fun u v e => (hD u v e).1) p).ne')

end Walk

section Collision
variable {m d : ℕ}

def weight (i : Fin m) : ℕ := i.val+1
private def cell (x : Fin m → (ZMod d)ˣ) (i a : Fin m) : ZMod d :=
  (weight i : ZMod d) * x a

private def graph (x : Fin m → (ZMod d)ˣ) : SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧ ∃ i j : Fin m, i ≠ j ∧ cell x i a = cell x j b
  symm := ⟨fun {a b} ⟨hab,i,j,hij,h⟩ => ⟨hab.symm,j,i,hij.symm,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem ratios_equal (hm : m ≤ 8) (hd : 64 < d)
    (hmin : 9 < d.minFac) (x : Fin m → (ZMod d)ˣ)
    {i j k l a b : Fin m}
    (he : cell x i a = cell x j b) (hf : cell x k a = cell x l b) :
    (weight i : ℚ) / (weight j : ℚ) = (weight k : ℚ) / (weight l : ℚ) := by
  have hw (i : Fin m) : 0 < weight i ∧ weight i ≤ 8 := by
    unfold weight
    have := i.isLt
    omega
  let W (i : Fin m) := ZMod.unitOfCoprime (weight i)
    (by exact (Nat.coprime_of_lt_minFac (hw i).1.ne' (by have := (hw i).2; omega)).symm : Nat.Coprime (weight i) d)
  have hW (i : Fin m) : (W i : ZMod d) = (weight i : ZMod d) := ZMod.coe_unitOfCoprime _ _
  have eu : W i * x a = W j * x b := Units.val_injective (by simpa [cell,hW] using he)
  have fu : W k * x a = W l * x b := Units.val_injective (by simpa [cell,hW] using hf)
  have ee : W i / W j = x b / x a := (div_eq_div_iff_mul_eq_mul).2 (by simpa only [mul_comm (x b) (W j)] using eu)
  have ff : W k / W l = x b / x a := (div_eq_div_iff_mul_eq_mul).2 (by simpa only [mul_comm (x b) (W l)] using fu)
  have hz := congrArg (fun z : (ZMod d)ˣ => (z : ZMod d))
    ((div_eq_div_iff_mul_eq_mul).mp (ee.trans ff.symm))
  simp only [Units.val_mul,hW,← Nat.cast_mul] at hz
  have hb (i j : Fin m) : weight i * weight j < d :=
    (Nat.mul_le_mul (hw i).2 (hw j).2).trans_lt hd
  have hnat : weight i * weight l = weight k * weight j := by
    simpa only [ZMod.val_natCast_of_lt (hb i l),ZMod.val_natCast_of_lt (hb k j)] using congrArg ZMod.val hz
  exact (div_eq_div_iff (by exact_mod_cast (hw j).1.ne') (by exact_mod_cast (hw l).1.ne')).2
    (by exact_mod_cast hnat)

private theorem simple_length_le {G : SimpleGraph (Fin m)} {u : Fin m} {p : G.Walk u u}
    (h : p.IsCycle) : p.length ≤ m := by
  let f (i : Fin p.length) := p.getVert i.val
  have hinj : Function.Injective f := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (h.getVert_injOn' (by omega : i.val ≤ p.length-1)
      (by omega : j.val ≤ p.length-1) he)
  simpa using Fintype.card_le_of_injective f hinj

set_option maxHeartbeats 1000000 in
/-- All simple collision cycles balance once d exceeds the maximum
product of at most eight factors. No search or primality hypothesis. -/
theorem consecutive_matching_above_power (hm : m ≤ 8) (hd : 8^8 < d)
    (hmin : 9 < d.minFac) (x : Fin m → (ZMod d)ˣ) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective
      (fun i => ((i.val+1 : ℕ) : ZMod d) * (x (σ i) : ZMod d)) := by
  classical
  let G := graph x
  have hd64 : 64 < d := lt_trans (by decide) hd
  have lab : ∀ a b : Fin m, ∃ i j : Fin m, G.Adj a b → cell x i a = cell x j b := by
    intro a b
    by_cases h : G.Adj a b
    · obtain ⟨_,i,j,_,h⟩ := h
      exact ⟨i,j,fun _ => h⟩
    · exact ⟨a,b,fun hc => (h hc).elim⟩
  choose I J hIJ using lab
  let N (a b : Fin m) := weight (I a b)
  let D (a b : Fin m) := weight (J a b)
  have hb (i : Fin m) : 0 < weight i ∧ weight i ≤ 8 := by
    unfold weight
    have := i.isLt
    omega
  let g (a b : Fin m) : ℚˣ := Units.mk0 ((N a b : ℚ) / (D a b : ℚ))
    (div_ne_zero (by exact_mod_cast (hb (I a b)).1.ne')
      (by exact_mod_cast (hb (J a b)).1.ne'))
  have hg (a b : Fin m) : (g a b : ℚ) = (N a b : ℚ) / (D a b : ℚ) := rfl
  have hrev (a b : Fin m) (e : G.Adj a b) : g b a = (g a b)⁻¹ := by
    apply Units.val_injective
    have he := ratios_equal hm hd64 hmin x (hIJ b a e.symm) (hIJ a b e).symm
    change (N b a : ℚ) / (D b a : ℚ) = ((g a b)⁻¹ : ℚˣ).val
    rw [he]
    change (weight (J a b) : ℚ) / (weight (I a b) : ℚ) =
      ((weight (I a b) : ℚ) / (weight (J a b) : ℚ))⁻¹
    exact (inv_div _ _).symm
  refine match_of_positive_balanced_gains (G:=G) g hrev ?_ ?_ (fun i => (weight i : ℚ)) ?_ ?_ (cell x) ?_
  · intro a b _
    rw [hg]
    exact div_pos (by exact_mod_cast (hb (I a b)).1) (by exact_mod_cast (hb (J a b)).1)
  · intro u p hp
    exact walk_gain_one_if_short N D hd (by decide) x g (fun a b _ => (hb (I a b)).2)
      (fun a b _ => hb (J a b)) (fun a b _ => hg a b) hIJ p ((simple_length_le hp).trans hm)
  · intro i j h
    change (weight i : ℚ) < (weight j : ℚ)
    exact_mod_cast (show weight i < weight j by exact Nat.add_lt_add_right h 1)
  · intro i
    exact_mod_cast (hb i).1
  · intro i j a b hij hab h
    have e : G.Adj a b := ⟨hab,i,j,hij,h⟩
    exact ⟨e, ratios_equal hm hd64 hmin x (hIJ _ _ e) h⟩

#print axioms walk_gain_one_if_short
#print axioms consecutive_matching_above_power
end Collision
end SunDistinctPowers.EightLocal
