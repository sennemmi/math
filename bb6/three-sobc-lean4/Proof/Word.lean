/- Shared declarations for the three six-state machines. No external dependencies. -/
namespace BB

abbrev W := List Bool
abbrev o := false
abbrev i := true
inductive Ctrl where | q | d | e | f deriving DecidableEq, Repr
structure Form where
  left : W
  ctrl : Ctrl
  right : W
  deriving DecidableEq, Repr

def pre (l : W) (x : Form) : Form := {x with left := l ++ x.left}
infixr:67 " ◁ " => pre

def Q (w : W) : Form := ⟨[], .q, w⟩
def D (w : W) : Form := ⟨[], .d, w⟩
def E (w : W) : Form := ⟨[], .e, w⟩
def F (w : W) : Form := ⟨[], .f, w⟩
def U : W := [i,o]
def J : W := [i,i,o]
def L (b : Bool) : W := [i,o,b,o]
def P (b : Bool) : W := [i,o,b,o,i,o]
def A (w : W) : Form := U ◁ F (o::w)
def C (w : W) : Form := [i] ◁ E w

abbrev RR := Form → Form → Prop
def Local (R : RR) (x y : Form) : Prop := ∀ l : W, R (l ◁ x) (l ◁ y)

/-- Only strictly positive (one or more raw TM steps) claims. -/
class Kernel (R : RR) : Prop where
  tr : ∀ {x y z}, R x y → R y z → R x z
  q0 : ∀ w, Local R (Q (o::w)) (D (i::w))
  q1b : ∀ b w, Local R (Q (i::b::w)) (P b ◁ Q w)
  q1 : Local R (Q [i]) (E [o])
  pd : ∀ b w, w ≠ [] → Local R (P b ◁ D w) (D (o::(!b)::w))
  ud : ∀ w, w ≠ [] → Local R (U ◁ D w) (C w)
  jd : ∀ w, w ≠ [] → Local R (J ◁ D w) (Q (i::w))
  pc : ∀ b w, Local R (P b ◁ C (o::w)) (C (o::(!b)::(!b)::w))
  pc1 : ∀ w, Local R (P i ◁ C w) (C (o::o::w))
  pc0 : ∀ w, Local R (P o ◁ C w) (U ◁ Q (i::o::w))
  pe0 : ∀ w, Local R (P o ◁ E w) (A w)
  pe1 : ∀ w, Local R (P i ◁ E w) (E (o::o::w))
  pa : ∀ b w, Local R (P b ◁ A w) (L b ◁ J ◁ Q (i::o::w))
  lc : ∀ b w, Local R (L b ◁ C w) (D (o::(!b)::w))
  ld0 : ∀ w, Local R (L o ◁ D (o::w)) (A w)
  ld1 : ∀ w, Local R (L i ◁ D (o::w)) (E (o::o::w))
  la1 : ∀ w, Local R (L i ◁ A w) (U ◁ J ◁ Q (i::o::w))
  la0 : ∀ w, Local R (L o ◁ A w) ([i,o,o,i,o] ◁ Q (i::o::w))
  ldu : ∀ w, w ≠ [] → Local R ([i,o,o,i,o] ◁ D w) (C (i::w))
  pq10 : ∀ b, Local R (P b ◁ Q [i,o]) (D [o,!b,o,o,o])
  pq11 : ∀ b, Local R (P b ◁ Q [i,i]) (D [o,!b,o,o,o,o])
  db : ∀ w, w ≠ [] → R (D w) (Q (i::w))
  cb : ∀ w, R (C w) (Q (o::w))
  ab : ∀ w, R (A w) (U ◁ Q (i::o::w))
end BB
