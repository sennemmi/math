import Word
namespace BB

variable {R : RR} {x y z : Form}

@[simp] theorem noPre (x : Form) : ([] : W) ◁ x = x := by cases x; rfl
theorem joint (l u : W) (x : Form) : (l ++ u) ◁ x = l ◁ u ◁ x := by
  simp [pre, List.append_assoc]

theorem Local.tr [Kernel R] (h : Local R x y) (g : Local R y z) : Local R x z :=
  fun l => Kernel.tr (h l) (g l)

theorem Local.prepend (h : Local R x y) (u : W) : Local R (u ◁ x) (u ◁ y) := by
  intro l
  rw [←joint, ←joint]
  exact h _

theorem Local.blank (h : Local R x y) : R x y := by simpa using h []

def us : Nat → W → W
  | 0, w => w
  | n+1, w => i :: o :: us n w

def ds : Nat → W → W
  | 0, w => w
  | n+1, w => o :: i :: ds n w

def zeros (n : Nat) (w : W) := List.replicate n o ++ w
def ones (n : Nat) (w : W) := List.replicate n i ++ w

@[simp] theorem z0 (w : W) : zeros 0 w = w := rfl
@[simp] theorem zs (n : Nat) (w : W) : zeros (n+1) w = o :: zeros n w := by
  simp [zeros,List.replicate_succ]
@[simp] theorem zlen (n : Nat) (w : W) : (zeros n w).length = n + w.length := by
  simp [zeros]
theorem zeros_add (n m : Nat) (w : W) : zeros (n+m) w = zeros n (zeros m w) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, zs, ih, zs]

def B : W → W
  | [] => []
  | a::s => P a ++ B s

def dd : W → W → W
  | [], w => w
  | a::s, w => o :: (!a) :: dd s w
def ee : W → W → W
  | [], w => w
  | a::s, w => (!a) :: (!a) :: ee s w
def I : W → W
  | [] => [i]
  | a::s => i::a::I s

def X (a : Nat) (b : W) := Q (us a (i::i::I b))
def N (w : W) := 2^w.length
@[simp] theorem n0 : N [] = 1 := rfl
@[simp] theorem ns (j : Bool) (w : W) : N (j::w) = N w * 2 := by
  simp [N, Nat.pow_succ]
theorem npos (w : W) : 0 < N w := Nat.pow_pos (by decide)
theorem nz (r : Nat) (w : W) : N (zeros r w) = 2^r * N w := by
  simp [N,Nat.pow_add]
theorem bapp (s t : W) : B (s++t) = B s ++ B t := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp [B, ih, List.append_assoc]
theorem bcons (a : Bool) (w : W) (x : Form) :
    B (a::w) ◁ x = P a ◁ B w ◁ x := joint _ _ _

theorem zjoin (k : Nat) (w : W) : ds k (o::w) = o::us k w := by
  induction k with
  | zero => rfl
  | succ n ih => rw [ds,ih,us]
theorem ojoin (k : Nat) (w : W) : i::ds k w = us k (i::w) := by
  induction k with
  | zero => rfl
  | succ n ih => rw [ds,us]; simp [ih]

theorem ljoin (k : Nat) (w : W) : (ds (k+1) w) = o :: us k (i::w) := by
  rw [ds,ojoin]
theorem push_us (k : Nat) (w : W) : us k (us 1 w) = us (k+1) w := by
  induction k with
  | zero => rfl
  | succ n ih => rw [us,ih];rfl
end BB
