import Init

/-! Leaf-to-root parity assignment for a rooted spanning tree.
It does not construct a spanning tree in the two-hole incidence graph. -/

namespace DensePrime.TreeParity

def bitSum (a b : Bool) : Bool := if a then !b else b

mutual
  inductive Tree where
    | node : Bool → Forest → Tree
  inductive Forest where
    | nil : Forest
    | cons : Tree → Forest → Forest
end

mutual
  def Tree.total : Tree → Bool
    | .node b cs => bitSum b (Forest.total cs)
  def Forest.total : Forest → Bool
    | .nil => false
    | .cons c cs => bitSum (Tree.total c) (Forest.total cs)
end

def Forest.incoming (edge : Tree → Bool) : Forest → Bool
  | .nil => false
  | .cons c cs => bitSum (edge c) (Forest.incoming edge cs)

theorem incoming_total : (cs : Forest) → Forest.incoming Tree.total cs = Forest.total cs
  | .nil => rfl
  | .cons c cs => by simp only [Forest.incoming, Forest.total, incoming_total cs]

/-- The parent edge of every nonroot vertex gets its subtree parity. -/
theorem total_solves (rhs : Bool) (cs : Forest) :
    bitSum (Tree.total (.node rhs cs)) (Forest.incoming Tree.total cs) = rhs := by
  rw [Tree.total, incoming_total]
  cases rhs <;> cases h : Forest.total cs <;> decide

/-- A constrained root has the right parity exactly when total demand is even. -/
theorem root_constraint_iff (rhs : Bool) (cs : Forest) :
    Forest.incoming Tree.total cs = rhs ↔ Tree.total (.node rhs cs) = false := by
  rw [incoming_total, Tree.total]
  cases rhs <;> cases h : Forest.total cs <;> decide

#print axioms total_solves
#print axioms root_constraint_iff

end DensePrime.TreeParity
