import DensePrimeOddPathConnectivity

/-! Resource-independent connectivity at one cut in an indexed backbone.
The local links are hypotheses about reachability in an arbitrary graph:
they need not be graph edges, and the graph may contain extra vertices.
No bit assignment, projected colour map or weighted lift is assumed here. -/
namespace DensePrime.CutBackbone

open IncidenceParity
open OddPathConnectivity (reach_symm col_from_left row_from_right)

variable {V E : Type*} {left right : E → V} {h c : Nat}

def colAnchor (C : Fin h → V) (hc : c < h) : V :=
  C ⟨0, by omega⟩

def rowAnchor (R : Fin h → V) (hc : c < h) : V :=
  R ⟨c, hc⟩

structure Segments (left right : E → V) (C R : Fin h → V)
    (hc : c < h) : Prop where
  colLeft (j : Fin h) (hj : j.val ≤ c) :
    Reach left right (C j) (colAnchor C hc)
  rowLeft (j : Fin h) (hj : j.val < c) :
    Reach left right (R j) (colAnchor C hc)
  colRight (j : Fin h) (hj : c < j.val) :
    Reach left right (C j) (rowAnchor R hc)
  rowRight (j : Fin h) (hj : c ≤ j.val) :
    Reach left right (R j) (rowAnchor R hc)

/-- The deleted diagonal at index `c` leaves the column of index `c`
on the left segment and the row of index `c` on the right segment. -/
theorem segments (C R : Fin h → V) (hc : c < h)
    (diag : ∀ j : Fin h, j.val ≠ c → Reach left right (C j) (R j))
    (step : ∀ j k : Fin h, k.val = j.val + 1 → Reach left right (R j) (C k)) :
    Segments left right C R hc := by
  have hC (j : Fin h) (hj : j.val ≤ c) :
      Reach left right (C j) (colAnchor C hc) :=
    col_from_left C R diag step hc j.val j.isLt hj
  have hR (j : Fin h) (hj : c ≤ j.val) :
      Reach left right (R j) (rowAnchor R hc) :=
    row_from_right C R diag step hc j hj
  refine ⟨hC, ?_, ?_, hR⟩
  · intro j hj
    exact .join (reach_symm (diag j (by omega))) (hC j (by omega))
  · intro j hj
    exact .join (diag j (by omega)) (hR j (by omega))

/-- Once both anchors reach the common node, each backbone vertex does. -/
theorem all_of_anchors {C R : Fin h → V} {hc : c < h} {root : V}
    (s : Segments left right C R hc)
    (hL : Reach left right (colAnchor C hc) root)
    (hR : Reach left right (rowAnchor R hc) root) :
    (∀ j, Reach left right (C j) root) ∧ (∀ j, Reach left right (R j) root) := by
  constructor
  · intro j
    by_cases hj : j.val ≤ c
    · exact .join (s.colLeft j hj) hL
    · exact .join (s.colRight j (by omega)) hR
  · intro j
    by_cases hj : j.val < c
    · exact .join (s.rowLeft j hj) hL
    · exact .join (s.rowRight j (by omega)) hR

/-- A crossing link and a free-root witness on either side suffice. Its
endpoints and witness may be vertices outside the indexed backbone. -/
theorem all_of_crossing {C R : Fin h → V} {hc : c < h} {a b u root : V}
    (s : Segments left right C R hc)
    (ha : Reach left right a (colAnchor C hc))
    (hb : Reach left right b (rowAnchor R hc))
    (hab : Reach left right a b)
    (hu : Reach left right u (colAnchor C hc) ∨ Reach left right u (rowAnchor R hc))
    (hf : Reach left right u root) :
    (∀ j, Reach left right (C j) root) ∧ (∀ j, Reach left right (R j) root) := by
  have cross : Reach left right (colAnchor C hc) (rowAnchor R hc) :=
    .join (reach_symm ha) (.join hab hb)
  rcases hu with hL | hR
  · have toRoot : Reach left right (colAnchor C hc) root := .join (reach_symm hL) hf
    exact all_of_anchors s toRoot (.join (reach_symm cross) toRoot)
  · have toRoot : Reach left right (rowAnchor R hc) root := .join (reach_symm hR) hf
    exact all_of_anchors s (.join cross toRoot) toRoot

/-- No crossing is needed if there is a free-root witness on each side.
The witnesses represent distinct free outputs if desired, as long as
both connect to the same unconstrained node in the graph. -/
theorem all_of_two_witnesses {C R : Fin h → V} {hc : c < h} {a b root : V}
    (s : Segments left right C R hc)
    (ha : Reach left right a (colAnchor C hc))
    (hb : Reach left right b (rowAnchor R hc))
    (haf : Reach left right a root) (hbf : Reach left right b root) :
    (∀ j, Reach left right (C j) root) ∧ (∀ j, Reach left right (R j) root) :=
  all_of_anchors s (.join (reach_symm ha) haf) (.join (reach_symm hb) hbf)

#print axioms segments
#print axioms all_of_crossing
#print axioms all_of_two_witnesses

end DensePrime.CutBackbone
