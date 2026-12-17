import Return
namespace BB
variable {b c v u y z s : W} {a n g h m t : Nat} {x : Form}

def incTail (n : Nat) (w : W) := us n (o::w)
def marker (n : Nat) (w : W) := us n (i::i::w)
def fromRun (s : W) (h : Nat) (z : W) := B s ◁ arm h (I z)

/-- Four possible returns after a first crossing, indexed by the last one or two bits. -/
structure Upper (R : RR) (h : Nat) (z v d : W) : Prop where
  exit1 : Local R (P i ◁ arm h (I z)) (C (o::incTail h d))
  exit00 : Local R (P o ◁ P o ◁ arm h (I z)) (C (o::incTail (h+1) d))
  exit10 : Local R (P i ◁ P o ◁ arm h (I z)) (C (o::o::marker h v))
  exit0 : Local R (P o ◁ arm h (I z)) (C (marker h v))
  rd1 : Ready (o::incTail h d)
  rd00 : Ready (o::incTail (h+1) d)
  rd10 : Ready (o::o::marker h v)
  rd0 : Ready (marker h v)

variable (R : RR) [Kernel R]

theorem pushUd (h : Nat) (q : Local R (P i ◁ Q v) (D (o::o::u))) :
    Local R (U ◁ outlet h v) (C (o::incTail h u)) := by
  have p := q_11 R h v u q
  rw [zjoin] at p
  exact (p.prepend U).tr (Kernel.ud _ (by simp))

theorem armL1 (e : 1≤h) :
    Local R (L i ◁ arm h v) (U ◁ outlet h v) := by
  cases h with
  | zero => contradiction
  | succ k => exact (Kernel.la1 _).tr ((jump R (k+1) v).prepend U)

theorem armL0 (e : 1≤h) :
    Local R (L o ◁ arm h v) (C (marker h v)) := by
  have ne : ds h (i::v) ≠ [] := by cases h <;> simp [ds]
  have p := ((q_0 R h v).prepend _).tr (Kernel.ldu _ ne)
  rw [ojoin] at p
  cases h with
  | zero => contradiction
  | succ k => exact (Kernel.la0 _).tr p

theorem upper (p : Block z g y) (e : Pairs z) (a : 1≤h) (k : h<g) (t : h%2=0) :
    ∃ v d, Upper R h z v d ∧ Sat d (g-h) y := by
  obtain ⟨v,sv,qv⟩ := evalX R p a (Nat.le_of_lt k)
  rw [show g+1-h=g-h+1 by omega] at sv
  obtain ⟨d,sd,qd⟩ := sv.next R (by omega)
  rw [Nat.add_sub_cancel] at sd
  have rem := p.rem
  have vd := sd.front (by omega)
  have vi := sv.front' (by omega)
  have ⟨w,ww⟩ := exit11 p e k sv vi
  have r (j : Bool) : Local R (P j ◁ arm h (I z)) (L j ◁ arm h v) :=
    (armStep R h a (I z) j).tr (qv.prepend _)
  have r0 := (r o).tr (armL0 R a)
  have r1 := ((r i).tr (armL1 R a)).tr (pushUd R h (qd i))
  have r10 := (r0.prepend (P i)).tr (Kernel.pc1 _)
  have r00 := ((r0.prepend (P o)).tr (Kernel.pc0 _)).tr (pushUd R (h+1) (qd i))
  exact ⟨_,_,⟨r1,r00,r10,r0,exit0 p e k (by omega) (by omega) sd vd,
    exit0 p e k (by omega) (by omega) sd vd,ww,w⟩,sd⟩

variable {R}

theorem padPath (q : Local R x (C (o::u))) (s : W) :
    Local R (B s ◁ x) (C (o::ee s u)) := by
  induction s with
  | nil => exact q
  | cons j s ih =>
    rw [bcons]
    exact (ih.prepend _).tr (Kernel.pc j _)

theorem strip (w : W) (l : w ≠ []) : ∃ p a, w = p ++ [a] := by
  induction w with
  | nil => contradiction
  | cons j w ih =>
    by_cases q : w=[]
    · exact ⟨[],j,by rw [q];rfl⟩
    obtain ⟨p,a,rfl⟩ := ih q
    exact ⟨j::p,a,rfl⟩

theorem end1 (p : W) (x : Form) (j : Bool) : B (p++[j]) ◁ x = B p ◁ P j ◁ x := by
  rw [blockJ,bcons]; rfl
theorem end2 (p : W) (x : Form) (j k : Bool) :
    B (p++[j,k]) ◁ x = B p ◁ P j ◁ P k ◁ x := by
  rw [blockJ,bcons,bcons k []];rfl

theorem Upper.weak (p : Upper R h z v u) (l : s ≠ []) :
    ∃ Y, Local R (fromRun s h z) (C Y) ∧ Ready Y := by
  obtain ⟨a,b,rfl⟩ := strip _ l
  unfold fromRun
  cases b with
  | true =>
    rw [end1];exact ⟨_,padPath p.exit1 _,p.rd1.eePad _⟩
  | false =>
    by_cases q : a=[]
    · rw [q];exact ⟨_,p.exit0,p.rd0⟩
    obtain ⟨s,j,rfl⟩ := strip _ q
    rw [List.append_assoc,show [j]++[false]=[j,false] from rfl,end2]
    cases j with
    | false => exact ⟨_,padPath p.exit00 _,p.rd00.eePad _⟩
    | true => exact ⟨_,padPath p.exit10 _,p.rd10.eePad _⟩

def Hard (s : W) : Prop := ∃ p : W, s = (o::o::p) ++ [i] ∨ s = (o::o::p) ++ [o,o]
def Dark (Y : W) : Prop := Ready Y ∧ (∃ w, Y = o::i::i::i::i::w) ∧ Y.length%2=1

theorem Dark.intro {p : W} (r : Ready (o::incTail h u)) (v : u.length%2=1) :
    Dark (o::ee (o::o::p) (incTail h u)) := by
  refine ⟨r.eePad _,⟨_,rfl⟩,?_⟩
  have e (w : W) (p : W) : (ee p w).length = 2*p.length + w.length := by
    induction p with
    | nil => simp [ee]
    | cons _ _ ih => simp [ee,ih];omega
  have f (n : Nat) : (us n (o::u)).length = 2*n + 1 + u.length := by
    induction n with
    | zero => simp [us];omega
    | succ _ ih => simp [us,ih];omega
  unfold incTail
  rw [List.length_cons,e,f];omega

theorem Upper.strong (p : Upper R h z v u) (l : Hard s) (r : u.length%2=1) :
    ∃ Y, Local R (fromRun s h z) (C Y) ∧ Dark Y := by
  obtain ⟨w,rfl|rfl⟩ := l
  · unfold fromRun; rw [end1]
    exact ⟨_,padPath p.exit1 _,Dark.intro p.rd1 r⟩
  · unfold fromRun; rw [end2]
    exact ⟨_,padPath p.exit00 _,Dark.intro p.rd00 r⟩
end BB
