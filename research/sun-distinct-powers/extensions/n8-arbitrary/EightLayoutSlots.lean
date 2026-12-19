import EightLayoutCertificate

namespace SunDistinctPowers.EightLocal
open scoped BigOperators

/-- Turn the checked list layout into a typed bijection of dependent
slots. Weight entries remain available as a certified local list. -/
theorem slots_of_checked_layout {K : Type*} [Fintype K]
    (width : K → ℕ) (hw : ∀ k, 0 < width k) (hsum : ∑ k, width k = 8) :
    ∃ slot : (Σ k, Fin (width k)) ≃ Fin 8,
      ∀ k, List.ofFn (fun i : Fin (width k) => (slot ⟨k,i⟩).val+1)
        ∈ permittedWeights (width k) := by
  classical
  let N := Fintype.card K
  let e : Fin N ≃ K := (Fintype.equivFin K).symm
  let ns := List.ofFn (fun j => width (e j))
  have hns : ∀ i ∈ ns, 0 < i := by
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact hw _
  have htot : ns.sum = 8 := by
    change (List.ofFn (fun j => width (e j))).sum = 8
    rw [List.sum_ofFn, Equiv.sum_comp e width, hsum]
  obtain ⟨B,hB,hflat,htab⟩ := valid_layout_exists ns hns htot
  have hlen : B.length = N := by
    have h := congrArg List.length hB
    simpa [ns] using h
  let block (k : K) := B.get ((e.symm k).cast hlen.symm)
  have hbmem (k : K) : block k ∈ B := List.get_mem _ _
  have hwidth (k : K) : (block k).length = width k := by
    have h := List.ext_getElem_iff.mp hB
    have hh := h.2 (e.symm k).val (by rw [List.length_map,hlen]; exact (e.symm k).isLt)
      (by simpa [ns] using (e.symm k).isLt)
    simpa [block,ns,List.get_eq_getElem] using hh
  let g (z : Σ k, Fin (width k)) : ℕ :=
    (block z.1).get (z.2.cast (hwidth z.1).symm)
  have hgmem (z : Σ k, Fin (width k)) : g z ∈ [1,2,3,4,5,6,7,8] := by
    apply hflat.mem_iff.mp
    exact List.mem_flatten.mpr ⟨block z.1,hbmem _,List.get_mem _ _⟩
  have hf (z : Σ k, Fin (width k)) : 1 ≤ g z ∧ g z ≤ 8 := by
    have h := hgmem z
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  let slotFn (z : Σ k, Fin (width k)) : Fin 8 := ⟨g z-1,by have := hf z; omega⟩
  have hsval (z : Σ k, Fin (width k)) : (slotFn z).val+1 = g z := by
    change g z-1+1=g z
    have := hf z
    omega
  have hN : B.flatten.Nodup := (hflat.nodup_iff).2 (by decide)
  obtain ⟨hn,hd⟩ := List.nodup_flatten.mp hN
  have hI : Function.Injective slotFn := by
    rintro ⟨k,i⟩ ⟨l,j⟩ hh
    have h : g ⟨k,i⟩ = g ⟨l,j⟩ := by rw [← hsval,← hsval,hh]
    have hk : k=l := by
      by_contra hne
      have ht : g ⟨k,i⟩ ∈ block k := List.get_mem _ _
      have hu : g ⟨l,j⟩ ∈ block l := List.get_mem _ _
      have hh' : (e.symm k).val ≠ (e.symm l).val :=
        fun hh => hne (e.symm.injective (Fin.ext hh))
      rcases lt_or_gt_of_ne hh' with hlt|hlt
      · have hb : List.Disjoint (block k) (block l) :=
          List.pairwise_iff_get.mp hd _ _ hlt
        exact (List.disjoint_left.mp hb ht) (h ▸ hu)
      · have hb : List.Disjoint (block l) (block k) :=
          List.pairwise_iff_get.mp hd _ _ hlt
        exact (List.disjoint_left.mp hb hu) (h ▸ ht)
    subst l
    have hh : i.cast (hwidth k).symm = j.cast (hwidth k).symm :=
      (List.nodup_iff_injective_get.mp (hn _ (hbmem k))) h
    have hij : i=j := Fin.ext (congrArg (fun u : Fin ((block k).length) => u.val) hh)
    subst j
    rfl
  have hbij : Function.Bijective slotFn :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hI,by simpa using hsum⟩
  refine ⟨Equiv.ofBijective slotFn hbij,?_⟩
  intro k
  have he : List.ofFn (fun i : Fin (width k) => g ⟨k,i⟩) = block k := by
    apply List.ext_getElem
    · simp [hwidth]
    · intro i hi hj
      simp [g,List.get_eq_getElem]
  change List.ofFn (fun i : Fin (width k) => (slotFn ⟨k,i⟩).val+1) ∈ _
  simp only [hsval,he]
  rw [← hwidth k]
  exact htab _ (hbmem k)

#print axioms slots_of_checked_layout
end SunDistinctPowers.EightLocal
