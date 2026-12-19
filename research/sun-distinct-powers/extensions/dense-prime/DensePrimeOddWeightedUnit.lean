import DensePrimeWeightedMatching
import DensePrimeOddUnitPath

/-! The actual weighted arithmetic progression whenever d/λ−a is a
unit. This consumes general weighted graph lifting and produces a full
rainbow, rather than assuming the existence of an incidence graph. -/
namespace DensePrime.OddWeightedUnit

open DensePrime.BinaryCarry DensePrime.OddUnitPath DensePrime.OddPathWiring

private theorem weighted_injective {h : Nat} [NeZero h] (s : ZMod h)
    (u slope μ : (ZMod h)ˣ) (hμ : (μ:ZMod h)=1+(slope:ZMod h)) :
    Function.Injective (fun i : Fin h => V s u i.val+(slope:ZMod h)*V s u (i.val+1)) := by
  intro i j he
  change V s u i.val+(slope:ZMod h)*V s u (i.val+1)=
    V s u j.val+(slope:ZMod h)*V s u (j.val+1) at he
  rw [vertex_succ,vertex_succ] at he
  have hdiff := congrArg (fun x : ZMod h => x-(slope:ZMod h)*(u:ZMod h)) he
  have he₁ : (μ:ZMod h)*V s u i.val=(μ:ZMod h)*V s u j.val := by
    rw [hμ]
    linear_combination hdiff
  have hv := congrArg (fun x : ZMod h => (↑μ⁻¹:ZMod h)*x) he₁
  have hh : (↑μ⁻¹:ZMod h)*(μ:ZMod h)=1 := by simp
  exact (vertices_bijective s u).1 (by simpa only [←mul_assoc,hh,one_mul] using hv)

/-- Weighted progression route for two non-opposite projected endpoints.
The weights and the stride are genuine units modulo the possibly
composite base. The four high bits are unconstrained. -/
theorem weighted_unit_two_hole {h : Nat} [NeZero h] (a d : ZMod h)
    (slope μ u : (ZMod h)ˣ) (hμ : (μ:ZMod h)=1+(slope:ZMod h))
    (hu : (u:ZMod h)=(↑slope⁻¹:ZMod h)*d-a)
    (ha : a≠0) (hd : d≠0) (had : a+d≠0) (r₀ ra c₀ cb : Bool) :
    DensePrime.PathSlots.Rainbow h (encode h 0 r₀) (encode h a.val ra)
      (encode h 0 c₀) (encode h d.val cb) := by
  classical
  let s : ZMod h := (↑slope⁻¹:ZMod h)*d
  have hs : (slope:ZMod h)*s=d := by
    have hh : (slope:ZMod h)*(↑slope⁻¹:ZMod h)=1 := by simp
    simp only [s,←mul_assoc,hh,one_mul]
  have hs₀ : s≠0 := by intro h; apply hd; simpa [h] using hs.symm
  let v : Fin h ≃ ZMod h := Equiv.ofBijective _ (vertices_bijective s u)
  have hV₀ : V s u 0=s := by simp [V]
  have hVlast : V s u (h-1)=a := (endpoints_and_deleted_colour a s u hu).2.1
  have hVh : V s u (h-1+1)=s := by rw [vertex_succ,hVlast,hu]; change a+(s-a)=s; ring
  obtain ⟨c,hc⟩ := v.surjective 0
  change V s u c.val=0 at hc
  have hc₀ : 0<c.val := by
    by_contra! H
    have he : c.val=0 := by omega
    rw [he,hV₀] at hc
    exact hs₀ hc
  have hc₁ : c.val<h-1 := by
    by_contra! H
    have he : c.val=h-1 := by have := c.isLt; omega
    rw [he,hVlast] at hc
    exact ha hc
  let W : Fin h → ZMod h := fun i => V s u i.val+(slope:ZMod h)*V s u (i.val+1)
  have hW := weighted_injective s u slope μ hμ
  let tag : Step h → Fin h := fun i => ⟨(W (initial i)).val,ZMod.val_lt _⟩
  have tagInj : Function.Injective tag := by
    intro i j he
    have hv := congrArg Fin.val he
    have hw : W (initial i)=W (initial j) := by
      exact ZMod.val_injective h hv
    exact Fin.ext (congrArg (fun t : Fin h => t.val) (hW hw))
  let last : Fin h := ⟨h-1,by have := c.isLt; omega⟩
  let miss : Fin h := ⟨(W last).val,ZMod.val_lt _⟩
  have hmiss (i : Step h) : tag i≠miss := by
    intro he
    have hv := congrArg Fin.val he
    have hw : W (initial i)=W last := by
      exact ZMod.val_injective h hv
    have he' : i.val=h-1 := congrArg (fun t : Fin h => t.val) (hW hw)
    have := i.isLt
    omega
  have hmiss₀ : (miss.val:ZMod h)≠0 := by
    change (((W last).val:Nat):ZMod h)≠0
    rw [ZMod.natCast_zmod_val]
    change V s u (h-1)+(slope:ZMod h)*V s u (h-1+1)≠0
    rwa [hVlast,hVh,hs]
  have htag (i : Step h) : ((tag i).val:ZMod h)=v (initial i)+(slope:ZMod h)*v (terminal i) := by
    change (((W (initial i)).val:Nat):ZMod h)=W (initial i)
    exact ZMod.natCast_zmod_val _
  have htotal := WeightedMatching.rainbow_of_weighted_path c hc₀ hc₁ v slope μ hμ hc tag tagInj
    miss hmiss hmiss₀ htag r₀ ra c₀ cb
  have he₀ : v c=0 := hc
  have he₁ : v last=a := hVlast
  let first : Fin h := ⟨0,by have := c.isLt; omega⟩
  have he₂ : v first=s := hV₀
  change DensePrime.PathSlots.Rainbow h (encode h (v c).val r₀) (encode h (v last).val ra)
    (encode h ((slope:ZMod h)*v c).val c₀) (encode h ((slope:ZMod h)*v first).val cb) at htotal
  simpa only [he₀,he₁,he₂,hs,mul_zero,ZMod.val_zero] using htotal

#print axioms weighted_unit_two_hole

end DensePrime.OddWeightedUnit
