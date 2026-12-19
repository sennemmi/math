import DensePrimeEvenModFourLift

/-! Exact colour fibres discharge the lifting module's independent pair premise. -/
namespace DensePrime.EvenModFourPairs

open DensePrime.BinaryCarry DensePrime.EvenModFourColours
open DensePrime.EvenModFourResources DensePrime.EvenModFourLift

private theorem exhaust {T B : Type*} {v : T → B} (inj : Function.Injective v)
    {e f : T} (hne : e≠f) {p q : B} {S : T → Prop} (he : S e) (hf : S f)
    (rule : ∀ g, S g ↔ v g=p ∨ v g=q) :
    ∀ g, S g ↔ g=e ∨ g=f := by
  intro g
  constructor
  · intro hg
    rcases (rule g).mp hg with G|G <;> rcases (rule e).mp he with E|E <;>
      rcases (rule f).mp hf with F|F
    · exact Or.inl (inj (G.trans E.symm))
    · exact Or.inl (inj (G.trans E.symm))
    · exact Or.inr (inj (G.trans F.symm))
    · exact (hne (inj (E.trans F.symm))).elim
    · exact (hne (inj (E.trans F.symm))).elim
    · exact Or.inr (inj (G.trans F.symm))
    · exact Or.inl (inj (G.trans E.symm))
    · exact Or.inl (inj (G.trans E.symm))
  · rintro (rfl | rfl)
    · exact he
    · exact hf

private theorem strip {a n r k : Nat} (D : Data a n r)
    (hk : k=r%(a+n)) : k=r ∨ k+(a+n)=r := by
  have hR := D.hr
  change r<2*(a+n) at hR
  by_cases h : r<a+n
  · exact Or.inl (hk.trans (Nat.mod_eq_of_lt h))
  · rw [Nat.mod_eq_sub_mod (by omega : a+n≤r),
      Nat.mod_eq_of_lt (by omega : r-(a+n)<a+n)] at hk
    exact Or.inr (by omega)

theorem colour_pairs {a n r : Nat} (D : Data a n r) : ColourPair D := by
  intro e f hne hef
  let z := (zi D e).val
  let k := z/2
  have hz : z<H a n := (zi D e).isLt
  have hk : k<a+n := by dsimp [k,z,H] at *; omega
  have key (g : Tri a n r) : zi D g=zi D e ↔ label a n (raw g)=z :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext (show (zi D g).val = (zi D e).val from h)⟩
  by_cases par : z%2=0
  · have ze : z=2*k := by dsimp [k]; omega
    have code (g : Tri a n r) : zi D g=zi D e ↔
        (k≠r ∧ k≠a ∧ raw g=evenSource a n k) ∨
        (k+(a+n)≠r ∧ raw g=evenSource a n (k+(a+n))) := by
      rw [key,ze]
      exact even_fibre D hk g.property
    have kr : k≠r := by
      intro h
      have ep := ((code e).mp rfl).resolve_left (fun H => H.1 h)
      have fp := ((code f).mp hef.symm).resolve_left (fun H => H.1 h)
      exact hne (raw_inj (ep.2.trans fp.2.symm))
    have ka : k≠a := by
      intro h
      have ep := ((code e).mp rfl).resolve_left (fun H => H.2.1 h)
      have fp := ((code f).mp hef.symm).resolve_left (fun H => H.2.1 h)
      exact hne (raw_inj (ep.2.trans fp.2.symm))
    have kR : k+(a+n)≠r := by
      intro h
      have ep := ((code e).mp rfl).resolve_right (fun H => H.1 h)
      have fp := ((code f).mp hef.symm).resolve_right (fun H => H.1 h)
      exact hne (raw_inj (ep.2.2.trans fp.2.2.symm))
    have kres : k≠r%(a+n) := fun h => (strip D h).elim kr kR
    have zR : z≠2*(r%(a+n)) := by omega
    have zA : z≠2*a := by omega
    exact ⟨⟨zi D e,zR,zA⟩,
      exhaust (p:=evenSource a n k) (q:=evenSource a n (k+(a+n)))
        raw_inj hne rfl hef.symm (fun g => (code g).trans
          ⟨fun H => H.elim (fun K => Or.inl K.2.2) (fun K => Or.inr K.2),
           fun H => H.elim (fun K => Or.inl ⟨kr,ka,K⟩) (fun K => Or.inr ⟨kR,K⟩)⟩)⟩
  · have ze : z=2*k+1 := by dsimp [k]; omega
    have zR : z≠2*(r%(a+n)) := by omega
    have zA : z≠2*a := by omega
    exact ⟨⟨zi D e,zR,zA⟩, exhaust raw_inj hne rfl hef.symm (fun g => by
      rw [key,ze]
      exact odd_fibre D hk g.property)⟩

theorem rainbow_connected {a n r : Nat} (D : Data a n r) (hrsep : r≠2*a)
    (connected : ∀ v : Vert a n r, Walk D v none)
    (rr r0 cr ca : Bool) (opposite : r=0 → rr≠r0) :
    DensePrime.PathSlots.Rainbow (H a n)
      (encode (H a n) r rr) (encode (H a n) 0 r0)
      (encode (H a n) r cr) (encode (H a n) (2*a) ca) :=
  rainbow D hrsep connected (colour_pairs D) rr r0 cr ca opposite

#print axioms colour_pairs
#print axioms rainbow_connected

end DensePrime.EvenModFourPairs
