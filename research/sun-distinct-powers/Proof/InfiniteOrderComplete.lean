import RealMatching
import InfiniteOrder

/-! The common base is used only through powers of a single element; the
ambient group need not commute. The rational slopes need not be distinct. -/

namespace SunDistinctPowers.InfiniteOrderComplete

open SunDistinctPowers

variable {G : Type*} [Group G]

/-- Equality of nonzero integer powers (both signs of the powers are allowed). -/
def Commensurable (a b : G) : Prop :=
  ∃ u v : ℤ, u≠0 ∧ v≠0 ∧ a^v=b^u

theorem commensurable_refl (a : G) : Commensurable a a := ⟨1,1,one_ne_zero,one_ne_zero,rfl⟩

theorem commensurable_symm {a b : G} (h : Commensurable a b) : Commensurable b a := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  exact ⟨v,u,hv,hu,he.symm⟩

theorem commensurable_trans {a b c : G} (h : Commensurable a b) (k : Commensurable b c) :
    Commensurable a c := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  obtain ⟨s,t,hs,ht,hf⟩ := k
  obtain ⟨i,j,hi,hj,hij⟩ := common_zpow_trans hv hu ht hs he hf
  exact ⟨j,i,hj,hi,hij⟩

/-- Fixed infinite-order representative. Even repeated input elements or equal
slopes are harmless: it is the *exponent* sequence which is strictly increasing. -/
theorem fixed_base_zpow_matching {m : ℕ} (x : G) (hx : orderOf x=0)
    (a : Fin m → G) (hcomm : ∀ i, Commensurable (a i) x)
    (e : Fin m → ℤ) (he : StrictMono e) (hpos : ∀ i, 0<e i) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (a (σ i))^(e i)) := by
  classical
  have witnesses : ∀ i : Fin m, ∃ u v : ℤ, u≠0 ∧ v≠0 ∧ (a i)^v=x^u := hcomm
  choose u v hu hv huv using witnesses
  let q (i : Fin m) : ℚ := (u i : ℚ)/(v i : ℚ)
  let w (i : Fin m) : ℚ := (e i : ℚ)
  have hq (i : Fin m) : q i≠0 :=
    div_ne_zero (by exact_mod_cast hu i) (by exact_mod_cast hv i)
  have hmono : StrictMono w := by
    intro i j h
    change (e i : ℚ)<(e j : ℚ)
    exact_mod_cast he h
  have hwp (i : Fin m) : 0 < w i := by
    change (0 : ℚ)<(e i : ℚ)
    exact_mod_cast hpos i
  obtain ⟨σ,hσ⟩ := RealMatching.absolute_slopes_assign w q hmono hwp hq
  refine ⟨σ,?_⟩
  intro i j h
  have hcross := slope_cross_of_collision (zpow_injective_of_order_zero hx)
    (huv (σ i)) (huv (σ j)) h
  apply hσ
  change (e i : ℚ)*((u (σ i) : ℚ)/(v (σ i) : ℚ)) =
    (e j : ℚ)*((u (σ j) : ℚ)/(v (σ j) : ℚ))
  rw [←mul_div_assoc,←mul_div_assoc]
  apply (div_eq_div_iff (by exact_mod_cast hv (σ i)) (by exact_mod_cast hv (σ j))).2
  exact_mod_cast hcross

/-- One commensurability class in an arbitrary group; integer exponents.
No exceptional small cardinalities are needed. -/
theorem class_zpow_matching {m : ℕ} (a : Fin m → G)
    (hinf : ∀ i, orderOf (a i)=0)
    (hcomm : ∀ i j : Fin m, i≠j → Commensurable (a i) (a j))
    (e : Fin m → ℤ) (he : StrictMono e) (hp : ∀ i, 0<e i) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (a (σ i))^(e i)) := by
  by_cases h : m=0
  · subst m
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  · let i₀ : Fin m := ⟨0,Nat.pos_of_ne_zero h⟩
    refine fixed_base_zpow_matching (a i₀) (hinf i₀) a ?_ e he hp
    intro i
    by_cases hi : i=i₀
    · rw [hi]
      exact commensurable_refl _
    · exact hcomm i i₀ hi

/-- Natural-exponent form for the manuscript. The input is a list of
different elements of one infinite-order commensurability class. -/
theorem infinite_class_distinct_powers {m : ℕ} (a : Fin m → G)
    (_ha : Function.Injective a) (hinf : ∀ i, orderOf (a i)=0)
    (hcomm : ∀ i j : Fin m, i≠j → Commensurable (a i) (a j))
    (e : Fin m → ℕ) (he : StrictMono e) (hp : ∀ i, 0<e i) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (a (σ i))^(e i)) := by
  let z (i : Fin m) : ℤ := e i
  have hz : StrictMono z := by
    intro i j h
    change (e i : ℤ)<(e j : ℤ)
    exact_mod_cast he h
  have hz0 (i : Fin m) : 0<z i := by
    change (0 : ℤ)<(e i : ℤ)
    exact_mod_cast hp i
  obtain ⟨σ,hσ⟩ := class_zpow_matching a hinf hcomm z hz hz0
  exact ⟨σ,by simpa only [z,zpow_natCast] using hσ⟩

/-- Equivalent orientation with the elements held fixed and exponents permuted. -/
theorem infinite_class_permute_exponents {m : ℕ} (a : Fin m → G)
    (ha : Function.Injective a) (hinf : ∀ i, orderOf (a i)=0)
    (hcomm : ∀ i j : Fin m, i≠j → Commensurable (a i) (a j))
    (e : Fin m → ℕ) (he : StrictMono e) (hp : ∀ i, 0<e i) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (a i)^(e (σ i))) := by
  obtain ⟨τ,hτ⟩ := infinite_class_distinct_powers a ha hinf hcomm e he hp
  refine ⟨τ.symm,?_⟩
  intro i j h
  apply τ.symm.injective
  apply hτ
  simpa only [Equiv.apply_symm_apply] using h

#print axioms fixed_base_zpow_matching
#print axioms class_zpow_matching
#print axioms infinite_class_distinct_powers
#print axioms infinite_class_permute_exponents
end SunDistinctPowers.InfiniteOrderComplete

