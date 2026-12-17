import EvalBlock
namespace BB
variable {b c v u y z : W} {a n g h m t : Nat}

def Fit (b : W) (a : Nat) : Prop :=
  Last b ∧ ∀ {h z}, Block b h z → h < a + 4*N b
def Inv (x : Form) : Prop :=
  ∃ a b, x = X a b ∧ 1 ≤ a ∧ Fit b a
def Ready (u : W) : Prop :=
  ∃ t b, Sat u t b ∧ 1 < t ∧ Fit b (t-1)

theorem Fit.up (f : Fit b a) (e : a≤n) : Fit b n := by
  refine ⟨f.1, fun p => ?_⟩
  have := f.2 p; omega
theorem Fit.extend (f : Fit b a) (j : Bool) (e : 2*a≤n+1) : Fit (j::b) n := by
  refine ⟨f.1.push _,fun p => ?_⟩
  obtain ⟨g,w,q,v⟩ := p.drop
  have := f.2 q
  rw [ns];omega
theorem quickFit (l : Last b) (e : 2*N b < a) : Fit b a := by
  refine ⟨l,fun p => ?_⟩
  have := Block.high p;omega

theorem Sat.switch (s : Sat (o::u) t b) (j : Bool) :
    ∃ q, Sat (j::u) q b ∧ t≤q+1 := by
  cases j with
  | false => exact ⟨_,s,by omega⟩
  | true =>
    cases s with
    | t0 => exact ⟨_,.t1,by decide⟩
    | t00 => exact ⟨_,.t10,by decide⟩
    | t01 => exact ⟨_,.t11,by decide⟩
    | p0 j x => exact ⟨_,.p1 j x,by omega⟩
theorem Ready.pad (p : Ready (o::u)) (j : Bool) : Ready (o::j::j::u) := by
  obtain ⟨t,b,s,k,f⟩ := p
  obtain ⟨q,sq,l⟩ := s.switch j
  have r := Sat.p0 j sq
  rw [hd_cons,show (j == j) = i by cases j <;> rfl] at r
  exact ⟨_,_,r,by omega,f.extend _ (by omega)⟩
theorem Ready.eePad (p : Ready (o::u)) (w : W) : Ready (o::ee w u) := by
  induction w with
  | nil => exact p
  | cons j w ih => exact ih.pad _
theorem Ready.ddPad (p : Ready u) (e : hd u = o) (w : W) : Ready (dd w u) := by
  induction w with
  | nil => exact p
  | cons j w ih =>
    obtain ⟨t,b,s,k,f⟩ := ih
    have r := Sat.p0 (!j) s
    have eq : hd (dd w u) = o := by cases w <;> simp [dd,e]
    rw [eq,show ((!j) == o) = j by cases j <;> rfl] at r
    exact ⟨_,_,r,by omega,f.extend _ (by omega)⟩

/-- All three upper exits have at most a three-quarter threshold deficit
    before arbitrary left padding. -/
theorem exitFit (p : Block z g y) (e : Pairs z) (m1 : h≤m) (m2 : m≤g) :
    Fit (zeros m (i::y)) (2^(m+1)*(g-h)-1) := by
  refine ⟨(p.last.push i).prepend _,fun q => ?_⟩
  obtain ⟨t,w,q1,_,rfl,_⟩ := Block.inv q
  obtain ⟨eq,_⟩ := q1.unique (p.stable e).2
  rw [eq,nz,ns,p.N]
  rw [show g + 6*N z - m = g-m + 6*N z by omega, Nat.mul_add]
  have a := Nat.mul_le_mul_left (2^(m+1)) (show g-m≤g-h by omega)
  have f : 2^(m+1)*(6*N z) = 12*(2^m*N z) := by
    rw [Nat.pow_succ, Nat.mul_assoc,←Nat.mul_assoc 2 6, Nat.mul_left_comm]
  have d : 4*(2^m*(N z*2*2)) = 16*(2^m*N z) := by
    rw [←Nat.mul_assoc (2^m),←Nat.mul_assoc (2^m)]
    omega
  rw [f,d]
  have := Nat.mul_pos (Nat.two_pow_pos m) (npos z)
  omega

theorem exit0 (p : Block z g y) (e : Pairs z) (a : h<g) (m1 : h≤m)
    (m2 : m≤g) (s : Sat u (g-h) y) (hd0 : hd u=o) :
    Ready (o :: us m (o::u)) := by
  have r := (Sat.p0 o s).shiftD rfl m
  rw [hd0,show (o == o)=i from rfl,←Nat.mul_assoc,←Nat.pow_succ,zjoin] at r
  have n := Nat.mul_pos (Nat.two_pow_pos m) (show 0<g-h by omega)
  exact ⟨_,_,r,by rw [Nat.pow_succ,Nat.mul_comm (2^m),Nat.mul_assoc];omega,exitFit p e m1 m2⟩

theorem Sat.shiftU (s : Sat v (g-h+1) y) (j : hd v=i) (m : Nat) :
    Sat (us m (i::i::v)) (2^(m+1)*(g-h)+1) (zeros m (i::y)) := by
  induction m with
  | zero =>
    have r := Sat.p1 i s
    rw [j,show (i == i)=i from rfl,show 2*(g-h+1)-1=2^(0+1)*(g-h)+1 by simp;omega] at r
    exact r
  | succ m ih =>
    have p := Sat.p1 o ih
    have eq : hd (us m (i::i::v))=i := by cases m <;> rfl
    rw [eq,show (o == i)=o from rfl] at p
    rw [Nat.pow_succ 2 (m+1),Nat.mul_comm (2^(m+1)),Nat.mul_assoc,zs]
    rw [show 2*(2^(m+1)*(g-h)+1)-1=2*(2^(m+1)*(g-h))+1 by omega] at p
    exact p

theorem exit11 (p : Block z g y) (e : Pairs z) (a : h<g)
    (s : Sat v (g-h+1) y) (j : hd v=i) :
    Ready (us h (i::i::v)) ∧ Ready (o::o::us h (i::i::v)) := by
  have r := s.shiftU j h
  have f := Nat.mul_pos (Nat.two_pow_pos (h+1)) (show 0<g-h by omega)
  refine ⟨⟨_,_,r,by omega,(exitFit p e (m:=h) (h:=h) (by omega) (by omega)).up (by omega)⟩,?_⟩
  have u := Sat.p0 o r
  have eq : hd (us h (i::i::v))=i := by cases h <;> rfl
  rw [eq,show (o == i)=o from rfl,←zs] at u
  refine ⟨_,_,u,by omega,(exitFit p e (m:=h+1) (h:=h) (by omega) (by omega)).up ?_⟩
  rw [Nat.pow_succ 2 (h+1),Nat.mul_comm (2^(h+1)),Nat.mul_assoc];omega
def Target (R : RR) (x : Form) : Prop := ∃ y, R x y ∧ Inv y
variable {R : RR} [Kernel R] {x y' : Form}

theorem Target.back (h : Target R y') (p : R x y') : Target R x := by
  obtain ⟨v,r,g⟩ := h; exact ⟨v,Kernel.tr p r,g⟩

theorem trgAux (r : R x (outlet n u)) (s : Sat u t b)
    (q : 1 ≤ n+(t-1)) (f : Fit b (n+(t-1))) : Target R x := by
  refine ⟨_,?_,_,_,rfl,q,f⟩
  rcases stepX R n u b t s with e | e
  · rw [←e];exact r
  · exact Kernel.tr r e

theorem trgReady (r : R x (outlet n u)) (p : Ready u) : Target R x := by
  obtain ⟨t,b,s,k,f⟩ := p
  exact trgAux r s (by omega) (f.up (by omega))

theorem trgEven (r : R x (outlet n u)) (ne : u≠[]) (ev : u.length%2=0)
    (first : n>0 ∨ hd u=o) : Target R x := by
  obtain ⟨t,b,s⟩ := makeSat u ne
  have ⟨l,u1,u2⟩ := s.even ev
  have v : 2*N b < n+(t-1) := by
    rcases first with w|w
    · omega
    · have := u2 w;omega
  exact trgAux r s (by omega) (quickFit l v)

theorem trgC (r : R x (C u)) (p : Ready u) : Target R x :=
  trgReady (n:=0) (Kernel.tr r (Kernel.tr (Kernel.cb u) (raw0 R 0 u))) p

theorem usSucc (k : Nat) (w : W) : us k (i::o::w) = us (k+1) w := push_us k w
theorem ddZ (k : Nat) (w u : W) : dd (zeros k w) u = ds k (dd w u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zs,dd,ih];rfl

theorem initialZeros (s : W) : (∃ k, s=zeros k []) ∨ (∃ k c, s=zeros k (i::c)) := by
  induction s with
  | nil => exact .inl ⟨0,rfl⟩
  | cons a v ih =>
    cases a with
    | true => exact .inr ⟨0,_,rfl⟩
    | false =>
      rcases ih with ⟨k,rfl⟩|⟨k,c,rfl⟩
      · exact .inl ⟨k+1,(zs _ _).symm⟩
      · exact .inr ⟨k+1,_,(zs _ _).symm⟩

theorem trgD {s Y : W} (r : R x (D (dd s Y))) (p : Ready Y)
    (e : ∃ w, Y=o::i::i::i::i::w) (oddY : Y.length%2=1) : Target R x := by
  obtain ⟨w,rfl⟩ := e
  have ne : dd s (o::i::i::i::i::w) ≠ [] := by cases s <;> simp [dd]
  have r' := Kernel.tr r (Kernel.db _ ne)
  rcases initialZeros s with ⟨k,rfl⟩ | ⟨k,c,rfl⟩
  · rw [ddZ,ojoin,dd,usSucc] at r'
    refine trgEven (n:=k+1) (u:=i::i::w) r' (by simp) ?_ (.inl (by omega))
    simp only [List.length_cons] at oddY ⊢;omega
  · rw [ddZ,ojoin,dd,usSucc] at r'
    exact trgReady (n:=k+1) (Kernel.tr r' (raw0 R (k+1) _)) (p.ddPad rfl c)

theorem trgArm {n : Nat} (a : 1≤n) (r : R x (arm n v)) (oddV : v.length%2=1) : Target R x := by
  cases n with
  | zero => contradiction
  | succ k =>
    have ne : ds (k+1) (i::v) ≠ [] := by simp [ds]
    have base := Kernel.tr r (Kernel.ab _)
    have q := Kernel.tr base (((q_0 R (k+1) v).prepend U).tr (Kernel.ud _ ne)).blank
    have p := Kernel.tr q (Kernel.tr (Kernel.cb _) (raw0 R 0 _))
    refine trgEven (n:=0) (u:=ds (k+1) (i::v)) p ne ?_ (.inr rfl)
    have sz (n : Nat) : (ds n (i::v)).length = 2*n+1+v.length := by
      induction n with
      | zero => simp [ds];omega
      | succ n ih => simp [ds,ih];omega
    rw [sz]; omega
end BB
