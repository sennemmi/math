import MainAssembly
import FiniteSlots
import CyclicBlockTransfer

namespace SunDistinctPowers.MainAssembly
open scoped BigOperators

set_option maxHeartbeats 2000000 in
/-- Solve the entire finite-order prefix once the uniform modular block
matcher is supplied. The class layout controls sizes 1, 2 and >=3. -/
theorem solve_finite_prefix {G : Type*} [Group G] {n m : ℕ} (hmn : m≤n)
    (horders : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n+1))
    (a : Fin m → G) (ha : Function.Injective a) (hfin : ∀ i, IsOfFinOrder (a i))
    (blockSolver : ∀ d r k : ℕ, 1<d → n+1<d.minFac → 3≤k → r+k≤n →
      ∀ q : Fin k → (ZMod d)ˣ, Function.Injective q →
        ∃ σ : Equiv.Perm (Fin k), Function.Injective
          (fun i => (r+(i.val:ZMod d)+1)*((q (σ i):(ZMod d)ˣ):ZMod d))) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (a (σ i))^(i.val+1)) := by
  classical
  let raw := fun i : Fin m => Subgroup.zpowers (a i)
  let K := Set.range raw
  let key (i : Fin m) : K := ⟨raw i,⟨i,rfl⟩⟩
  letI : Fintype K := (Set.finite_range raw).fintype
  let width (c : K) := Fintype.card {i : Fin m // key i=c}
  let E (c : K) : Fin (width c) ≃ {i : Fin m // key i=c} :=
    (Fintype.equivFin _).symm
  let I := (Σ c : K, Fin (width c))
  let labels : I ≃ Fin m := (Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv key)
  have htotal : (∑ c, width c)=m := by
    simpa only [Fintype.card_fin,Fintype.card_sigma,I] using Fintype.card_congr labels
  obtain ⟨L,hpair,hlong⟩ := FiniteSlots.finite_class_layout width
  let slot : I ≃ Fin m := L.trans (finCongr htotal)
  have slotVal (z : I) : (slot z).val=(L z).val := rfl
  let input (z : I) := a (labels z)
  let exponent (z : I) : ℕ := (slot z).val+1
  have exponent_pos (z : I) : 0<exponent z := by simp [exponent]
  have exponent_le (z : I) : exponent z≤n+1 := by
    have h := (slot z).isLt
    dsimp [exponent]
    omega
  have hk (z : I) : Subgroup.zpowers (input z)=z.1.val := congrArg Subtype.val (E z.1 z.2).property
  have hi (c : K) : Function.Injective (fun i : Fin (width c) => input ⟨c,i⟩) := by
    intro i j h
    have he := labels.injective (ha h)
    exact eq_of_heq (Sigma.mk.inj he).2
  have localMatch (c : K) : ∃ σ : Equiv.Perm (Fin (width c)),
      Function.Injective (fun i => (input ⟨c,σ i⟩)^(exponent ⟨c,i⟩)) := by
    by_cases hs : width c ≤ 1
    · refine ⟨Equiv.refl _,?_⟩
      intro i j _
      apply Fin.ext
      have hi' := i.isLt
      have hj' := j.isLt
      omega
    · let i₀ : Fin (width c) := ⟨0,by omega⟩
      let i₁ : Fin (width c) := ⟨1,by omega⟩
      have hine : i₀≠i₁ := by
        intro hh
        have hhv := congrArg Fin.val hh
        change 0=1 at hhv
        omega
      have hgroup (i : Fin (width c)) :
          Subgroup.zpowers (input ⟨c,i⟩)=Subgroup.zpowers (input ⟨c,i₀⟩) :=
        (hk ⟨c,i⟩).trans (hk ⟨c,i₀⟩).symm
      have hx1 : 1<orderOf (input ⟨c,i₀⟩) :=
        order_gt_one_of_two_generators _ _ (hfin _) (fun h=>hine (hi c h)) (hgroup i₁)
      by_cases h2 : width c=2
      · obtain ⟨p,q,hpq,hbound,hval⟩ := hpair c h2
        have hv₀ : exponent ⟨c,i₀⟩=p+1 := by simp [exponent,slotVal,hval,i₀]
        have hv₁ : exponent ⟨c,i₁⟩=q+1 := by simp [exponent,slotVal,hval,i₁]
        have hel := complementary_pair_good horders (input ⟨c,i₀⟩) (input ⟨c,i₁⟩)
          hx1 (by omega : p+1<q+1) (by omega : (p+1)+(q+1)≤n+1)
        have cover (i : Fin (width c)) : i=i₀ ∨ i=i₁ := by
          by_cases h0 : i.val=0
          · exact Or.inl (Fin.ext h0)
          · refine Or.inr (Fin.ext ?_)
            have hlt := i.isLt
            change i.val=1
            omega
        have hgood : (input ⟨c,i₀⟩)^(exponent ⟨c,i₀⟩) ≠
            (input ⟨c,i₁⟩)^(exponent ⟨c,i₁⟩) ∨
            (input ⟨c,i₁⟩)^(exponent ⟨c,i₀⟩) ≠ (input ⟨c,i₀⟩)^(exponent ⟨c,i₁⟩) := by
          rw [hv₀,hv₁]
          exact hel
        exact CharZeroModule.matching_on_pair i₀ i₁ hine cover
          (fun i j => (input ⟨c,j⟩)^(exponent ⟨c,i⟩)) hgood
      · have h3 : 3≤width c := by omega
        obtain ⟨r,hr⟩ := hlong c h2
        have hval (i : Fin (width c)) : exponent ⟨c,i⟩=r+i.val+1 := by
          simp [exponent,slotVal,hr]
        let last : Fin (width c) := ⟨width c-1,by omega⟩
        have hbound : r+width c≤n := by
          have hh := (slot ⟨c,last⟩).isLt
          rw [slotVal,hr] at hh
          change r + (width c-1)<m at hh
          omega
        obtain ⟨σ,hσ⟩ := finite_large_class_of_blocks horders h3 hbound
          (input ⟨c,i₀⟩) (hfin _) hx1 (fun i => input ⟨c,i⟩) (hi c) hgroup
          (fun d hd hp q hq => blockSolver d r (width c) hd hp h3 hbound q hq)
        exact ⟨σ,by simpa only [hval] using hσ⟩
  choose σ hσ using localMatch
  let P : Equiv.Perm I := Equiv.sigmaCongrRight σ
  let π : Equiv.Perm (Fin m) := slot.symm.trans (P.trans labels)
  let out (z : I) := (input (P z))^(exponent z)
  have hOut : Function.Injective out := by
    apply sigma_injective_of_sections out
    · intro p q h
      have hP (z : I) : Subgroup.zpowers (out z)=z.1.val := by
        change Subgroup.zpowers ((input (P z)) ^ exponent z)=z.1.val
        rw [preserve_zpowers horders (exponent_pos z) (exponent_le z) _ (hfin _), hk]
        rfl
      exact Subtype.ext ((hP p).symm.trans ((congrArg Subgroup.zpowers h).trans (hP q)))
    · intro c
      exact hσ c
  refine ⟨π,?_⟩
  intro i j h
  apply slot.symm.injective
  apply hOut
  simpa only [out,input,exponent,π,Equiv.trans_apply,Equiv.apply_symm_apply] using h

#print axioms solve_finite_prefix
end SunDistinctPowers.MainAssembly

