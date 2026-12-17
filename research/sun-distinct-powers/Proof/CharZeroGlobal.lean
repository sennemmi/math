import CharZeroLinear

namespace SunDistinctPowers.CharZeroModule
open Polynomial

/-- Match once the weights have been allotted to their orbit fibres.
The allocator is entirely combinatorial: cardinalities and avoidance
of one forbidden sum for each two-element fibre. -/
theorem matching_of_orbit_allocation {n : ℕ} {K M : Type*} [AddCommGroup M]
    (a : Fin n → ℚ) [Module (BlockRing a) M] (ha : Function.Injective a)
    (x : Fin n → M) (hx : Function.Injective x)
    (key : Fin n → K) (base : K → M) (labels : Fin n → (BlockRing a)ˣ)
    (hlab : ∀ i, x i = (labels i:BlockRing a) • base (key i))
    (hsep : ∀ i j, unitOrbit (R:=BlockRing a) (x i) (x j) → key i=key j)
    (alloc : ∀ ban : K → ℚ, ∃ wkey : Fin n → K,
      (∀ c, Nat.card {i // wkey i=c} = Nat.card {i // key i=c}) ∧
      ∀ c, Nat.card {i // key i=c}=2 → ∀ i j, wkey i=c → wkey j=c →
        i ≠ j → a i+a j ≠ ban c) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i =>
      (algebraMap ℚ[X] (BlockRing a) (X+C (a i))) • x (σ i)) := by
  classical
  let ban (c : K) : ℚ := if h : base c ≠ 0 then
    Classical.choose (unit_orbit_matching_avoiding a (base c) h) else 0
  obtain ⟨wkey,hcard,havoid⟩ := alloc ban
  let out := fun i j => (algebraMap ℚ[X] (BlockRing a) (X+C (a i))) • x j
  apply assemble_allocated_orbits wkey key out
  · intro i j k l h
    apply hsep
    obtain ⟨u,hu⟩ := weight_isUnit a i
    obtain ⟨v,hv⟩ := weight_isUnit a k
    apply unitOrbit_of_collision (u:=u) (v:=v)
    simpa only [hu,hv] using h
  · intro c
    let W := {i : Fin n // wkey i=c}
    let X := {i : Fin n // key i=c}
    let m := Fintype.card X
    have hcW : Fintype.card W=m := by
      simpa [W,X,m,Nat.card_eq_fintype_card] using hcard c
    let ew : Fin m ≃ W := (finCongr hcW.symm).trans (Fintype.equivFin W).symm
    let ex : Fin m ≃ X := (Fintype.equivFin X).symm
    by_cases hzero : base c=0
    · refine ⟨ew.symm.trans ex, ?_⟩
      intro i j _
      have hx0 (l : X) : x l.val=0 := by
        rw [hlab,l.property,hzero,smul_zero]
      apply ew.symm.injective
      apply ex.injective
      exact Subtype.ext (hx ((hx0 (ex (ew.symm i))).trans (hx0 (ex (ew.symm j))).symm))
    · have hban := Classical.choose_spec (unit_orbit_matching_avoiding a (base c) hzero)
      let Widx : Fin m → Fin n := fun i => (ew i).val
      let U (i : Fin m) := labels (ex i).val
      have hl (i : Fin m) : x (ex i).val = (U i : BlockRing a) • base c := by
        rw [hlab,(ex i).property]
      have hUi : Function.Injective (fun i => (U i:BlockRing a) • base c) := by
        intro i j h
        apply ex.injective
        apply Subtype.ext
        apply hx
        rwa [hl,hl]
      have hi : Function.Injective (fun i => a (Widx i)) :=
        ha.comp (Subtype.val_injective.comp ew.injective)
      have hsum (i j : Fin m) (hm : m=2) (hij : i≠j) :
          a (Widx i)+a (Widx j) ≠ Classical.choose (unit_orbit_matching_avoiding a (base c) hzero) := by
        have hm' : Nat.card {i : Fin n // key i=c}=2 := by simpa [Nat.card_eq_fintype_card,X,m] using hm
        have hh := havoid c hm' (ew i).val (ew j).val (ew i).property (ew j).property
          (fun h => hij (ew.injective (Subtype.ext h)))
        simpa only [Widx,ban,dif_pos hzero] using hh
      obtain ⟨π,hπ⟩ := hban m Widx hi U hUi hsum
      refine ⟨ew.symm.trans (π.trans ex),?_⟩
      intro i j h
      apply ew.symm.injective
      apply hπ
      simpa [out,Widx,U,hl] using h

#print axioms matching_of_orbit_allocation
end SunDistinctPowers.CharZeroModule
