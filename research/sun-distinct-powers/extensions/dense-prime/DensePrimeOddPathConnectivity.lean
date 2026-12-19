import DensePrimeOddPathWiring
import DensePrimeIncidenceParity
import DensePrimeOddUnitPath
import Lean.Elab.Tactic.Omega

/-! The row/column backbone of an odd-unit path has one missing
diagonal. A colour edge crosses the resulting cut. -/

namespace DensePrime.OddPathConnectivity

open IncidenceParity

variable {V E : Type*} {left right : E → V}

theorem reach_symm {a b : V} (H : Reach left right a b) :
    Reach left right b a := by
  induction H with
  | refl v => exact .refl v
  | edge e => exact .reverseEdge e
  | reverseEdge e => exact .edge e
  | join _ _ ih₁ ih₂ => exact .join ih₂ ih₁

section Backbone

variable {h c : Nat}


theorem col_from_left (C R : Fin h → V)
    (diag : ∀ j : Fin h, j.val ≠ c → Reach left right (C j) (R j))
    (step : ∀ j k : Fin h, k.val = j.val + 1 → Reach left right (R j) (C k))
    (hc : c < h) :
    ∀ (j : Nat) (hj : j < h), j ≤ c →
      Reach left right (C ⟨j, hj⟩) (C ⟨0, by omega⟩) := by
  intro j
  induction j with
  | zero => exact fun _ _ => .refl _
  | succ j ih =>
    intro hj hjc
    have hj' : j < h := by omega
    have hjne : j ≠ c := by omega
    exact .join (reach_symm (step ⟨j, hj'⟩ ⟨j+1, hj⟩ rfl))
      (.join (reach_symm (diag ⟨j, hj'⟩ hjne)) (ih hj' (by omega)))

theorem row_from_right_offset (C R : Fin h → V)
    (diag : ∀ j : Fin h, j.val ≠ c → Reach left right (C j) (R j))
    (step : ∀ j k : Fin h, k.val = j.val + 1 → Reach left right (R j) (C k))
    (hc : c < h) :
    ∀ (n : Nat) (hn : c+n < h),
      Reach left right (R ⟨c+n, hn⟩) (R ⟨c, hc⟩) := by
  intro n
  induction n with
  | zero => exact fun _ => .refl _
  | succ n ih =>
    intro hn
    have hn' : c+n < h := by omega
    have hne : c+(n+1) ≠ c := by omega
    exact .join (reach_symm (diag ⟨c+(n+1), hn⟩ hne))
      (.join (reach_symm (step ⟨c+n, hn'⟩ ⟨c+(n+1), hn⟩ rfl)) (ih hn'))

theorem row_from_right (C R : Fin h → V)
    (diag : ∀ j : Fin h, j.val ≠ c → Reach left right (C j) (R j))
    (step : ∀ j k : Fin h, k.val = j.val + 1 → Reach left right (R j) (C k))
    (hc : c < h) (j : Fin h) (hj : c ≤ j.val) :
    Reach left right (R j) (R ⟨c, hc⟩) := by
  have he : c + (j.val-c) = j.val := by omega
  have hn : c+(j.val-c)<h := by rw [he]; exact j.isLt
  have hfin : (⟨c+(j.val-c), hn⟩ : Fin h) = j := Fin.ext he
  simpa only [hfin] using row_from_right_offset C R diag step hc _ hn

end Backbone

section OddPath

open OddPathWiring

theorem connected_to_free {h c : Nat} (hh : h%2=1)
    (hc₀ : 0<c) (hc₁ : c<h-1) (hcM : c ≠ miss h) :
    ∀ a : Vertex h c, Walk a none := by
  let T : Triangle h c → Vertex h c := fun e => some (.inl e)
  let C : Fin h → Vertex h c := fun j => some (.inr (col j))
  let R : Fin h → Vertex h c := fun j => some (.inr (row j))
  let K : Shared h c → Vertex h c := fun j => some (.inr (colour j))
  let L := C ⟨0, by omega⟩
  let U := R ⟨c, by omega⟩
  have trow (e : Triangle h c) : Walk (T e) (R (ri e)) := by
    simpa only [T, R, resource_row, Option.map_some] using incident e 0
  have tcol (e : Triangle h c) : Walk (T e) (C (ci e)) := by
    simpa only [T, C, resource_col, Option.map_some] using incident e 1
  have tcolour (e : Triangle h c) (he : (zi e).val ≠ c ∧ (zi e).val ≠ miss h) :
      Walk (T e) (K ⟨zi e, he⟩) := by
    simpa only [T, K, resource_colour e he, Option.map_some] using incident e 2
  have transportDiag (j : Fin h) (hj : j.val ≠ c) : Walk (C j) (R j) := by
    let e : Triangle h c := .inl ⟨j, hj⟩
    exact .join (reach_symm (tcol e)) (trow e)
  have transportStep (j k : Fin h) (hk : k.val=j.val+1) : Walk (R j) (C k) := by
    let i : Step h := ⟨j.val, by have := k.isLt; omega⟩
    let e : Triangle h c := .inr i
    have hj' : ri e = j := Fin.ext rfl
    have hk' : ci e = k := Fin.ext hk.symm
    simpa only [hj', hk'] using Reach.join (reach_symm (trow e)) (tcol e)
  have cleft (j : Fin h) (hj : j.val ≤ c) : Walk (C j) L :=
    col_from_left C R transportDiag transportStep (by omega) j.val j.isLt hj
  have rright (j : Fin h) (hj : c ≤ j.val) : Walk (R j) U :=
    row_from_right C R transportDiag transportStep (by omega) j hj
  have rleft (j : Fin h) (hj : j.val<c) : Walk (R j) L :=
    .join (reach_symm (transportDiag j (by omega))) (cleft j (by omega))
  have cright (j : Fin h) (hj : c<j.val) : Walk (C j) U :=
    .join (transportDiag j (by omega)) (rright j (by omega))
  have leftTri (e : Triangle h c) (he : (ri e).val<c) : Walk (T e) L :=
    .join (trow e) (rleft (ri e) he)
  have rightTri (e : Triangle h c) (he : c ≤ (ri e).val) : Walk (T e) U :=
    .join (trow e) (rright (ri e) he)
  have bridge : Walk L U := by
    obtain ⟨i,j,hi,hj,hjc,hsides,hij⟩ := OddUnitPath.matching_indices_cross hh hc₀ hc₁
    let I : Step h := ⟨i,hi⟩
    let J : Diag h c := ⟨⟨j,hj⟩,hjc⟩
    let E : Triangle h c := .inr I
    let D : Triangle h c := .inl J
    have htag : zi E = zi D := Fin.ext hij
    have he : (zi E).val ≠ c ∧ (zi E).val ≠ miss h := by
      refine ⟨?_, tag_ne_missing hh I⟩
      rw [htag]
      exact hjc
    have hd : (zi D).val ≠ c ∧ (zi D).val ≠ miss h := htag ▸ he
    have hs : (⟨zi E, he⟩ : Shared h c) = ⟨zi D, hd⟩ := Subtype.ext htag
    have hedge : Walk (T E) (T D) := by
      have hE := tcolour E he
      rw [hs] at hE
      exact .join hE (reach_symm (tcolour D hd))
    rcases hsides with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
    · exact .join (reach_symm (leftTri E hi')) (.join hedge (rightTri D (by change c ≤ j; omega)))
    · exact .join (reach_symm (leftTri D hj')) (.join (reach_symm hedge) (rightTri E hi'))
  have triSide (e : Triangle h c) : Walk (T e) L ∨ Walk (T e) U := by
    by_cases he : (ri e).val<c
    · exact Or.inl (leftTri e he)
    · exact Or.inr (rightTri e (by omega))
  let free : Triangle h c := .inl ⟨⟨miss h, by unfold miss half; omega⟩, Ne.symm hcM⟩
  have freeEdge : Walk (T free) none := by
    have hz : (zi free).val=c ∨ (zi free).val=miss h := Or.inr rfl
    simpa only [T, resource_free free hz, Option.map_none] using incident free 2
  have rootsToFree : Walk L none ∧ Walk U none := by
    rcases triSide free with hL | hU
    · have w : Walk L none := .join (reach_symm hL) freeEdge
      exact ⟨w, .join (reach_symm bridge) w⟩
    · have w : Walk U none := .join (reach_symm hU) freeEdge
      exact ⟨.join bridge w, w⟩
  have allTriangles (e : Triangle h c) : Walk (T e) none :=
    (triSide e).elim (fun he => .join he rootsToFree.1) (fun he => .join he rootsToFree.2)
  intro a
  rcases a with _ | (e | (j | (j | j)))
  · exact .refl _
  · exact allTriangles e
  · change Walk (R j) none
    by_cases hj : j.val<c
    · exact .join (rleft j hj) rootsToFree.1
    · exact .join (rright j (by omega)) rootsToFree.2
  · change Walk (C j) none
    by_cases hj : j.val ≤ c
    · exact .join (cleft j hj) rootsToFree.1
    · exact .join (cright j (by omega)) rootsToFree.2
  · change Walk (K j) none
    let e : Triangle h c := .inl ⟨j.val,j.property.1⟩
    have he : (zi e).val≠c ∧ (zi e).val≠miss h := j.property
    exact .join (reach_symm (tcolour e he)) (allTriangles e)

#print axioms connected_to_free

end OddPath
end DensePrime.OddPathConnectivity
