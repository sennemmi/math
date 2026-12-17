import Counter

namespace BB

def bit (n : Nat) : Bool := decide (n%2 = 0)

inductive Block : W → Nat → W → Prop
  | emp : Block [] 6 [i]
  | run {c h z} (r : Nat) (p : Block c h z) (ok : r < h) :
    Block (zeros r (i::c)) (2^(r+1) * (h-r)) (zeros r (bit r::z))

/-- Every run of zeroes, including a possible initial run, has even length. -/
inductive Pairs : W → Prop
  | emp : Pairs []
  | run {c} (r : Nat) (p : Pairs c) (ev : r%2 = 0) : Pairs (zeros r (i::c))

variable {b c z w : W} {h g r n : Nat}

theorem endneq (n : Nat) (w : W) (k : Bool) : zeros n (k::w) ≠ [] := by
  cases n <;> simp
theorem eqrun (e : zeros r (i::b) = zeros n (i::c)) : r = n ∧ b = c := by
  induction r generalizing n with
  | zero => cases n <;> simp_all [i,o]
  | succ r ih =>
    cases n with
    | zero => simp [i,o] at e
    | succ k =>
      simp only [zs,List.cons.injEq,true_and] at e
      obtain ⟨rfl,rfl⟩ := ih e
      exact ⟨rfl,rfl⟩

theorem end_eqrun (e : Last b) : ∃ r c, b = zeros r (i::c) ∧ (c=[] ∨ Last c) := by
  induction b with
  | nil => exact absurd rfl e.nz
  | cons a v ih =>
    have q : a=i ∧ v=[] ∨ Last v := by
      obtain ⟨u,x⟩ := e
      cases u with
      | nil => simp at x;exact .inl x
      | cons g w => simp at x;exact .inr ⟨w,x.2⟩
    cases a with
    | true => exact ⟨0,v,rfl,q.imp_left And.right⟩
    | false =>
      obtain ⟨r,c,rfl,p⟩ := ih (q.resolve_left (by simp [i]))
      exact ⟨r+1,c,by rw [zs],p⟩

theorem Block.inv (p : Block (zeros r (i::c)) h z) :
    ∃ t y, Block c t y ∧ r < t ∧ h = 2^(r+1)*(t-r) ∧ z = zeros r (bit r::y) := by
  generalize q : zeros r (i::c) = b at p
  cases p with
  | emp => exact absurd q (endneq _ _ _)
  | run n a k =>
    obtain ⟨rfl,rfl⟩ := eqrun q
    exact ⟨_,_,a,k,rfl,rfl⟩

theorem Pairs.inv (p : Pairs (zeros r (i::c))) : Pairs c ∧ r%2=0 := by
  generalize q : zeros r (i::c) = b at p
  cases p with
  | emp => exact absurd q (endneq _ _ _)
  | run n a k =>
    obtain ⟨rfl,rfl⟩ := eqrun q
    exact ⟨a,k⟩

theorem Block.unique (p : Block b h z) (q : Block b g w) : h = g ∧ z = w := by
  induction p generalizing g w with
  | emp =>
    generalize e : ([]:W) = b at q
    cases q with
    | emp => exact ⟨rfl,rfl⟩
    | run => exact absurd e.symm (endneq _ _ _)
  | run r _ _ ih =>
    obtain ⟨_,_,a,_,rfl,rfl⟩ := q.inv
    obtain ⟨rfl,rfl⟩ := ih a
    exact ⟨rfl,rfl⟩

theorem Block.min4 (p : Block b h z) :
    6 ≤ h ∧ h%2=0 ∧ (b≠[] → h%4=0) := by
  induction p with
  | emp => simp
  | @run c t y r a k ih =>
    obtain ⟨m,e,_⟩ := ih
    match r with
    | 0 => simp; omega
    | 1 => simp; omega
    | n+2 =>
      rw [show 2^(n+2+1)*(t-(n+2)) = 8*(2^n*(t-(n+2))) from by
        rw [Nat.add_assoc,Nat.pow_add,Nat.mul_comm (2^n),Nat.mul_assoc]]
      have := Nat.mul_pos (Nat.two_pow_pos n) (show 0<t-(n+2) by omega)
      omega

theorem Block.rem (p : Block b h z) : h%2=0 := p.min4.2.1
theorem Block.low (p : Block b h z) : 6 ≤ h := p.min4.1
theorem Block.high (p : Block b h z) : h ≤ 6 * N b := by
  induction p with
  | emp => decide
  | @run c t y r a k ih =>
    rw [nz,ns]
    have u := Nat.mul_le_mul_left (2^(r+1)) (show t-r ≤ 6 * N c by omega)
    rw [Nat.pow_succ] at *
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using u

theorem Block.len (p : Block b h z) : z.length = b.length + 1 := by
  induction p with
  | emp => rfl
  | run _ _ _ ih => simp [ih, Nat.add_assoc]
theorem Block.N (p : Block b h z) : BB.N z = BB.N b * 2 := by
  simp [BB.N,p.len,Nat.pow_succ]
theorem Block.last (p : Block b h z) : Last z := by
  induction p with
  | emp => exact ⟨[],rfl⟩
  | run r _ _ ih => exact (ih.push _).prepend _
theorem Pairs.pad (p : Pairs z) (l : Last z) (ev : r%2=0) : Pairs (zeros r z) := by
  obtain ⟨n,c,rfl,_⟩ := end_eqrun l
  rw [←zeros_add]
  exact .run _ p.inv.1 (by have := p.inv.2;omega)
theorem Block.pairs (p : Block b h z) : Pairs z := by
  induction p with
  | emp => exact .run 0 .emp rfl
  | run r a _ ih =>
    by_cases e : r%2=0
    · rw [show bit r = i from by simp [bit,e,i]]
      exact .run _ ih e
    · rw [show bit r = o from by simp [bit,e,o]]
      have eq (v : W) : zeros r (o::v) = zeros (r+1) v := by rw [zeros_add];simp
      rw [eq]
      exact ih.pad a.last (by omega)
theorem zeros_app (r : Nat) (b v : W) : zeros r b ++ v = zeros r (b ++ v) := by
  simp [zeros,List.append_assoc]

theorem Block.stable (p : Block b h z) (e : Pairs b) :
    z = b ++ [i] ∧ Block z (h + 6*BB.N b) (z ++ [i]) := by
  induction p with
  | emp => exact ⟨rfl,.run 0 .emp (by decide)⟩
  | @run c t y r a k ih =>
    obtain ⟨d,ev⟩ := e.inv
    obtain ⟨yz,hz⟩ := ih d
    have q := Block.run r hz (by omega)
    have b1 : bit r = i := by simp [bit,ev,i]
    simp only [b1] at q ⊢
    constructor
    · rw [zeros_app,yz]; rfl
    · rw [zeros_app,List.cons_append,nz,ns]
      rw [show t+6*BB.N c-r = t-r+6*BB.N c by omega, Nat.mul_add] at q
      simpa only [b1,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using q

theorem Block.dvd (p : Block (zeros r c) h z) : ∃ d, h = 2^(r+1)*d := by
  induction r generalizing c with
  | zero =>
    have a := p.rem
    exact ⟨h/2,by simp;omega⟩
  | succ r _ =>
    -- The initial run is at least r+1 long.
    generalize q : zeros (r+1) c = b at p
    cases p with
    | emp => simp at q
    | @run y t z n e k =>
      have cmp : ∀ a b : Nat, ∀ w : W, zeros a w = zeros b (i::y) → a ≤ b := by
        intro a b w
        induction a generalizing b with
        | zero => intros;omega
        | succ a ih =>
          cases b with
          | zero => simp [i,o]
          | succ b =>
            intro h
            simp at h
            have := ih b h
            omega
      have x := cmp _ _ _ q
      refine ⟨2^(n-(r+1))*(t-n), ?_⟩
      rw [←Nat.mul_assoc,←Nat.pow_add,show r+1+1+(n-(r+1))=n+1 by omega]

theorem Block.change (p : Block b h z) (q : Block z g w) : h ≠ g := by
  induction p generalizing g w with
  | emp => obtain ⟨rfl,_⟩ := q.unique (.run 0 .emp (by decide));decide
  | @run c t y r a k ih =>
    by_cases ev : r%2=0
    · rw [show bit r=i by simp [bit,ev,i]] at q
      obtain ⟨g,w,q1,j,rfl,_⟩ := q.inv
      intro e
      have := Nat.mul_left_cancel (Nat.two_pow_pos _) e
      exact ih q1 (by omega)
    · rw [show bit r=o by simp [bit,ev,o],show zeros r (o::y) = zeros (r+1) y by rw [zeros_add];simp] at q
      obtain ⟨d,rfl⟩ := q.dvd
      intro e
      rw [Nat.pow_succ 2 (r+1),Nat.mul_assoc] at e
      have := Nat.mul_left_cancel (Nat.two_pow_pos _) e
      have := a.rem
      omega

theorem Block.drop (p : Block (j::b) h z) : ∃ g w, Block b g w ∧ h ≤ 2*g := by
  generalize e : j::b = a at p
  cases p with
  | emp => contradiction
  | @run c t y r a k =>
    cases r with
    | zero =>
      simp at e
      rw [e.2]
      exact ⟨_,_,a,by simp⟩
    | succ r =>
      simp at e
      rw [e.2]
      refine ⟨_,_,.run r a (by omega),?_⟩
      rw [Nat.pow_succ 2 (r+1),Nat.mul_comm (2^(r+1)),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem Block.dropAll (p : Block (c++b) h z) :
    ∃ g w, Block b g w ∧ h ≤ BB.N c * g := by
  induction c generalizing h z with
  | nil => exact ⟨_,_,p,by simp⟩
  | cons j c ih =>
    obtain ⟨m,y,d,e⟩ := Block.drop p
    obtain ⟨g,w,q,v⟩ := ih d
    refine ⟨g,w,q,?_⟩
    rw [ns,Nat.mul_comm (BB.N c),Nat.mul_assoc]
    omega
/-- The rightmost failed threshold test, with its exact valid suffix. -/
theorem splitB (b : W) (l : b = [] ∨ Last b) :
    (∃ h z, Block b h z) ∨
    (∃ p r y h z, b = p ++ zeros r (i::y) ∧ (p=[] ∨ Last p) ∧
      Block y h z ∧ h ≤ r ∧ (Pairs b → Pairs y ∧ r%2 = 0)) := by
  rcases l with rfl|l
  · exact .inl ⟨_,_,.emp⟩
  obtain ⟨n,c,bq,q⟩ := end_eqrun l
  rw [bq]
  rcases splitB c q with ⟨h,z,v⟩ | ⟨p,r,y,h,z,e,lp,k,m,d⟩
  · by_cases a : n < h
    · exact .inl ⟨_,_,.run n v a⟩
    · exact .inr ⟨[],n,c,h,z,rfl,.inl rfl,v,by omega,fun q => q.inv⟩
  · refine .inr ⟨zeros n (i::p),r,y,h,z,?_,?_,k,m,fun q => d q.inv.1⟩
    · rw [e,zeros_app];rfl
    · right
      rcases lp with rfl|e
      · exact ⟨List.replicate n o,rfl⟩
      · exact (e.push _).prepend _
termination_by b.length
decreasing_by rw [bq,zlen,List.length_cons];omega

theorem Block.pad (p : Block b h z) (n : Nat) :
    ∃ w, Block (ones n b) (2^n*h) w := by
  induction n with
  | zero => simpa [ones] using (show ∃ w, Block b h w from ⟨_,p⟩)
  | succ n ih =>
    obtain ⟨w,q⟩ := ih
    have s := q.low
    have u := Block.run 0 q (by omega)
    rw [Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc]
    simpa [ones,List.replicate_succ] using (show ∃ w, Block _ _ w from ⟨_,u⟩)
end BB
