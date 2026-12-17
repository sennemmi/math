import Threshold
namespace BB
variable {b c y z u v : W} {r t h n g : Nat}

theorem Sat.shiftD (s : Sat u t b) (e : hd u = o) (r : Nat) :
    Sat (ds r u) (2^r*t) (zeros r b) := by
  induction r with
  | zero => simp [ds,s]
  | succ k ih =>
    have f : hd (ds k u) = o := by cases k <;> simp [ds,e]
    have q := Sat.p0 i ih
    rw [Nat.pow_succ, Nat.mul_comm (2^k),Nat.mul_assoc]
    simpa [ds,f,i,o] using q

theorem Sat.shift (s : Sat u t b) (e : t%2=r%2) :
    Sat (ds r (o::o::u)) (2^(r+1)*t) (zeros r (bit r::b)) := by
  have q := (Sat.p0 o s).shiftD rfl r
  have m : (o == hd u) = bit r := by
    rw [s.head,e]
    by_cases f : r%2=0
    · rw [show decide (r%2=1) = false by simp [f],show bit r=i by simp [bit,i,f]];rfl
    · have f' : r%2=1 := by omega
      rw [show decide (r%2=1) = true by simp [f'],show bit r=o by simp [bit,o,f]];rfl
  rw [m,←Nat.mul_assoc,←Nat.pow_succ] at q
  exact q

def arm (n : Nat) (u : W) := A (us (n-1) (o::u))
def outlet (n : Nat) (u : W) := Q (us n (i::i::u))

theorem blockJ (s v : W) (x : Form) : B (s++v) ◁ x = B s ◁ B v ◁ x := by
  rw [bapp,joint]
theorem bsplit (r : Nat) (s : W) (x : Form) :
    B (zeros r s) ◁ x = B (zeros r []) ◁ B s ◁ x := by
  simp [zeros,blockJ]
theorem zsucc (n : Nat) (x : Form) :
    B (zeros (n+1) []) ◁ x = P o ◁ B (zeros n []) ◁ x := by
  rw [zs,bcons]

variable (R : RR) [Kernel R]

theorem pushX (n : Nat) (b : W) :
    Local R (X n b) (B (zeros n (i::b)) ◁ E [o]) := by
  induction n with
  | zero => exact qI R (i::b)
  | succ k ih =>
    rw [zs,bcons]
    exact (Kernel.q1b o _).tr (ih.prepend _)

theorem jump (n : Nat) (v : W) :
    Local R (J ◁ Q (us n (o::v))) (outlet n v) := by
  have ne : ds n (i::v) ≠ [] := by cases n <;> simp [ds]
  have q := ((q_0 R n v).prepend J).tr (Kernel.jd _ ne)
  rw [ojoin] at q;exact q

theorem armStep (n : Nat) (e : 1≤n) (v : W) (b : Bool) :
    Local R (P b ◁ arm n v) (L b ◁ outlet n v) := by
  cases n with
  | zero => contradiction
  | succ k => exact (Kernel.pa _ _).tr ((jump R (k+1) v).prepend (L b))

theorem arm0 (n : Nat) (e : 1≤n) (s : Local R (P i ◁ Q v) (D (o::o::u))) :
    Local R (P o ◁ arm n v) (arm (n+1) u) := by
  have q := q_11 R n v u s
  rw [zjoin] at q
  exact (armStep R n e v o).tr ((q.prepend _).tr (Kernel.ld0 _))

theorem arm1 (n : Nat) (e : 1≤n) (s : Local R (P i ◁ Q v) (D (o::o::u))) :
    Local R (P i ◁ arm n v) (E (o::ds n (o::o::u))) := by
  have q := q_11 R n v u s
  rw [zjoin] at q
  rw [zjoin]
  exact (armStep R n e v i).tr ((q.prepend _).tr (Kernel.ld1 _))

theorem walk (s : Sat u t b) (e : 1≤n) (k : n≤t) :
    ∃ v, Sat v (t+1-n) b ∧ Local R (B (zeros n []) ◁ E (o::u)) (arm n v) := by
  induction n with
  | zero => contradiction
  | succ j ih =>
    rw [zsucc]
    by_cases r : j=0
    · rw [r]
      exact ⟨u, by simpa using s, Kernel.pe0 _⟩
    obtain ⟨v,sv,d⟩ := ih (by omega) (by omega)
    obtain ⟨w,sw,rw'⟩ := sv.next R (by omega)
    refine ⟨w,?_, (d.prepend _).tr (arm0 R j (by omega) (rw' i))⟩
    rwa [show t+1-(j+1)=t+1-j-1 by omega]

theorem lift_block (s : Sat u t b) (e : t%2=0) (k : r < t) :
    ∃ v, Sat v (2^(r+1)*(t-r)) (zeros r (bit r::b)) ∧
      Local R (B (i::zeros r []) ◁ E (o::u)) (E (o::v)) := by
  rw [bcons]
  by_cases a : r=0
  · subst r
    exact ⟨_,s.shift (r:=0) e, Kernel.pe1 _⟩
  obtain ⟨v,sv,rv⟩ := walk R s (n:=r) (by omega) (by omega)
  obtain ⟨w,sw,xw⟩ := sv.next R (by omega)
  rw [show t+1-r-1=t-r by omega] at sw
  exact ⟨_,sw.shift (by omega),(rv.prepend _).tr (arm1 R r (by omega) (xw i))⟩

theorem evaluate (p : Block b h z) :
    ∃ u, Sat u h z ∧ Local R (B (i::b) ◁ E [o]) (E (o::u)) := by
  induction p with
  | emp => exact ⟨_,.t00,Kernel.pe1 _⟩
  | @run c t y r a k ih =>
    obtain ⟨u,su,ru⟩ := ih
    obtain ⟨v,sv,rv⟩ := lift_block R su a.rem k
    have eq : i::zeros r (i::c) = (i::zeros r [])++(i::c) := by simp [zeros]
    rw [eq,blockJ]
    exact ⟨_,sv,(ru.prepend _).tr rv⟩

theorem from_stack (p : Block b h z) (e : 1≤n) (g : n≤h) :
    ∃ w, Sat w (h+1-n) z ∧ Local R (B (zeros n (i::b)) ◁ E [o]) (arm n w) := by
  obtain ⟨u,su,ru⟩ := evaluate R p
  obtain ⟨w,sw,rw'⟩ := walk R su e g
  rw [bsplit]
  exact ⟨_,sw,(ru.prepend _).tr rw'⟩

theorem evalX (p : Block b h z) (e : 1≤n) (g : n≤h) :
    ∃ w, Sat w (h+1-n) z ∧ Local R (X n b) (arm n w) := by
  obtain ⟨w,sw,rw'⟩ := from_stack R p e g
  exact ⟨_,sw,(pushX R _ _).tr rw'⟩

theorem critical (p : Block b h z) :
    Local R (B (zeros h (i::b)) ◁ E [o]) (arm h (I z)) := by
  obtain ⟨w,sw,rw'⟩ := from_stack R p (n:=h) (by have := p.low;omega) (by omega)
  rwa [←sw.endEq (by omega)]
end BB
