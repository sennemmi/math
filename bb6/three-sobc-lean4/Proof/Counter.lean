import Util
namespace BB
def Last (b : W) : Prop := ∃ v : W, b = v ++ [i]
theorem Last.push {b : W} (e : Last b) (c : Bool) : Last (c::b) := by
  obtain ⟨v,rfl⟩ := e
  exact ⟨c::v,rfl⟩
theorem Last.prepend {b : W} (e : Last b) (c : W) : Last (c ++ b) := by
  obtain ⟨v,rfl⟩ := e
  exact ⟨c ++ v,by simp⟩
theorem Last.nz {b : W} (e : Last b) : b ≠ [] := by
  obtain ⟨v,rfl⟩ := e
  simp
def hd (v : W) : Bool := v.headD o
@[simp] theorem hd_cons (a : Bool) (v : W) : hd (a::v) = a := rfl

/-- Sat u h b means u has h-1 increments left and terminates at I(b).
    The relation omits empty payloads, which no entrance needs. -/
inductive Sat : W → Nat → W → Prop
  | t0 : Sat [o] 2 []
  | t1 : Sat [i] 1 []
  | t00 : Sat [o,o] 6 [i]
  | t10 : Sat [i,o] 5 [i]
  | t01 : Sat [o,i] 14 [i,i]
  | t11 : Sat [i,i] 13 [i,i]
  | p0 {u h b} (j : Bool) : Sat u h b → Sat (o::j::u) (2*h) ((j == hd u)::b)
  | p1 {u h b} (j : Bool) : Sat u h b → Sat (i::j::u) (2*h-1) ((j == hd u)::b)

variable {u b : W} {t : Nat}
theorem makeSat (u : W) (e : u ≠ []) : ∃ h z, Sat u h z := by
  match u with
  | [] => contradiction
  | [false] => exact ⟨_,_,.t0⟩
  | [true]  => exact ⟨_,_,.t1⟩
  | [false,false] => exact ⟨_,_,.t00⟩
  | [true,false] => exact ⟨_,_,.t10⟩
  | [false,true] => exact ⟨_,_,.t01⟩
  | [true,true] => exact ⟨_,_,.t11⟩
  | a::j::w::v =>
    obtain ⟨h,z,q⟩ := makeSat (w::v) (by simp)
    cases a
    · exact ⟨_,_,.p0 j q⟩
    · exact ⟨_,_,.p1 j q⟩

theorem Sat.nz (s : Sat u t b) : u ≠ [] := by cases s <;> simp
theorem Sat.pos (s : Sat u t b) : 0 < t := by induction s <;> omega
theorem Sat.head (s : Sat u t b) : hd u = decide (t % 2 = 1) := by
  cases s with
  | p0 _ _ => simp
  | p1 _ q => have := q.pos; simp;omega
  | _ => rfl
theorem Sat.front (s : Sat u t b) (e : t % 2 = 0) : hd u = o := by rw [s.head,e];rfl
theorem Sat.front' (s : Sat u t b) (e : t % 2 = 1) : hd u = i := by rw [s.head,e];rfl

theorem Sat.even (s : Sat u t b) (e : u.length % 2 = 0) :
    Last b ∧ 2 * N b < t ∧ (hd u = o → 2 * N b + 1 < t) := by
  induction s with
  | @p0 u h z j _ ih =>
    obtain ⟨l,n,_⟩ := ih (by simp only [List.length_cons] at e;omega)
    exact ⟨l.push _,by rw [ns]; omega,fun _ => by rw [ns]; omega⟩
  | @p1 u h z j _ ih =>
    obtain ⟨l,n,_⟩ := ih (by simp only [List.length_cons] at e;omega)
    exact ⟨l.push _,by rw [ns]; omega,by simp [i,o]⟩
  | t1 | t0 => contradiction
  | t00 | t10 => exact ⟨⟨[],rfl⟩,by decide, by decide⟩
  | t01 | t11 => exact ⟨⟨[i],rfl⟩,by decide,by decide⟩
theorem Sat.odd (s : Sat u t b) (e : t ≤ 2 * N b) : u.length % 2 = 1 := by
  by_cases g : u.length % 2 = 0
  · have := (s.even g).2.1; omega
  · omega
theorem Sat.endEq (s : Sat u t b) (e : t = 1) : u = I b := by
  induction s with
  | @p1 u h z j q ih =>
    have a := q.pos
    have k : h = 1 := by omega
    have f := q.front' (by omega)
    rw [f,ih k,I]
    cases j <;> rfl
  | t1 => rfl
  | _ => omega
variable (R : RR) [Kernel R]
theorem Sat.next (s : Sat u t b) (e : 1 < t) :
    ∃ v, Sat v (t-1) b ∧ ∀ a, Local R (P a ◁ Q u) (D (o::(!a)::v)) := by
  have simple (w : W) (a : Bool) : Local R (P a ◁ Q (o::w)) (D (o::(!a)::i::w)) :=
    ((Kernel.q0 w).prepend (P a)).tr (Kernel.pd _ _ (by simp))
  induction s with
  | t1 => contradiction
  | t0 => exact ⟨_,.t1,simple []⟩
  | t00 => exact ⟨_,.t10,simple [o]⟩
  | t01 => exact ⟨_,.t11,simple [i]⟩
  | t10 => exact ⟨_,.p0 o .t0, Kernel.pq10⟩
  | t11 => exact ⟨_,.p0 o .t00, Kernel.pq11⟩
  | @p0 u h z j q _ =>
    exact ⟨_,.p1 j q,simple (j::u)⟩
  | @p1 u h z j q ih =>
    obtain ⟨v,sv,rv⟩ := ih (by omega)
    have eq : ((!j) == hd v) = (j == hd u) := by
      rw [sv.head,q.head]
      by_cases p : h % 2 = 0
      · rw [p,show (h-1)%2=1 by omega];cases j <;> rfl
      · rw [show h%2=1 by omega,show (h-1)%2=0 by omega];cases j <;> rfl
    refine ⟨o::(!j)::v, ?_, fun a => ?_⟩
    · have q' := Sat.p0 (!j) sv
      rw [eq,show 2*(h-1)=2*h-1-1 by omega] at q'
      exact q'
    · exact (((Kernel.q1b j u).tr (rv j)).prepend (P a)).tr (Kernel.pd _ _ (by simp))

theorem qI (b : W) : Local R (Q (I b)) (B b ◁ E [o]) := by
  induction b with
  | nil => exact Kernel.q1
  | cons a v ih =>
    rw [I,bcons]
    exact (Kernel.q1b a _).tr (ih.prepend (P a))

theorem q_0 (k : Nat) (w : W) :
    Local R (Q (us k (o::w))) (D (ds k (i::w))) := by
  induction k with
  | zero => exact Kernel.q0 w
  | succ k ih =>
    refine (Kernel.q1b o _).tr ((ih.prepend _).tr (Kernel.pd o _ ?_))
    cases k <;> simp [ds]

theorem q_11 (k : Nat) (u v : W)
    (h : Local R (P i ◁ Q u) (D (o::o::v))) :
    Local R (Q (us k (i::i::u))) (D (ds k (o::o::v))) := by
  induction k with
  | zero => exact (Kernel.q1b i u).tr h
  | succ k ih =>
    refine (Kernel.q1b o _).tr ((ih.prepend _).tr (Kernel.pd o _ ?_))
    rw [zjoin]; simp

theorem raw0 (k : Nat) (w : W) :
    R (Q (us k (o::w))) (Q (us k (i::i::w))) := by
  have e : ds k (i::w) ≠ [] := by cases k <;> simp [ds]
  have q := Kernel.tr (q_0 R k w).blank (Kernel.db _ e)
  rw [ojoin] at q
  exact q

theorem raw11 (k : Nat) (u v : W) (h : Local R (P i ◁ Q u) (D (o::o::v))) :
    R (Q (us k (i::i::u))) (Q (us (k+1) (i::i::v))) := by
  have q := q_11 R k u v h
  rw [zjoin] at q
  have r := Kernel.tr q.blank (Kernel.db _ (by simp))
  have id : (i::o::us k (o::v)) = us (k+1) (o::v) := rfl
  rw [id] at r
  exact Kernel.tr r (raw0 R _ _)

theorem stepX (k : Nat) (u b : W) (h : Nat) (s : Sat u h b) :
    (Q (us k (i::i::u)) = X (k+(h-1)) b) ∨ R (Q (us k (i::i::u))) (X (k+(h-1)) b) := by
  induction h using Nat.strongRecOn generalizing u k with
  | ind h ih =>
    by_cases p : 1 < h
    · obtain ⟨v,sv,hv⟩ := s.next R p
      have r := raw11 R k u v (hv i)
      have q := ih (h-1) (by omega) (k+1) v sv
      rw [show k+1+(h-1-1) = k+(h-1) by omega] at q
      right
      rcases q with g | g
      · rw [←g]; exact r
      · exact Kernel.tr r g
    · have := s.pos
      have he : h = 1 := by omega
      left
      rw [s.endEq he, he];rfl
end BB
