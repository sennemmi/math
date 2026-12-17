import Upper
namespace BB
variable {b c v u y z s w : W} {a n g h m t r : Nat} {x : Form}

theorem hardZ (q : 4 ≤ n) : Hard (zeros n []) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+4 := ⟨n-4,by omega⟩
  refine ⟨zeros j [],.inr ?_⟩
  have e := zeros_add j 2 ([]:W)
  rw [show j+4=j+2+1+1 by omega,zs,zs,e]
  simp [zeros_app]

def badprefix (n : Nat) (w : W) (r : Nat) := zeros n (i::w) ++ zeros r []
theorem badne (n r : Nat) (w : W) : badprefix n w r ≠ [] := by
  simp [badprefix,endneq]

theorem hardBad (n r : Nat) (q : 2≤n) (e : r%2=0) (l : w=[] ∨ Last w) :
    Hard (badprefix n w r) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  unfold badprefix
  by_cases ek : r=0
  · rw [ek,z0,List.append_nil,zs,zs]
    rcases l with rfl|⟨p,rfl⟩
    · refine ⟨zeros j [],.inl ?_⟩
      simp [zeros_app]
    · refine ⟨zeros j (i::p),.inl ?_⟩
      simp [zeros_app]
  obtain ⟨k,rfl⟩ : ∃ k, r=k+2 := ⟨r-2,by omega⟩
  refine ⟨zeros j (i::w) ++ zeros k [],.inr ?_⟩
  rw [zs,zs,zeros_add k]
  simp [zeros_app]

theorem cutZeros (n h : Nat) (w : W) (k : h≤n) :
    zeros n w = zeros (n-h) [] ++ zeros h w := by
  rw [zeros_app,List.nil_append,←zeros_add,Nat.sub_add_cancel k]

variable (R : RR) [Kernel R]

theorem overshoot (p : Block y h z) (q : h<n) :
    Local R (X n y) (fromRun (zeros (n-h) []) h z) := by
  have a := pushX R n y
  rw [cutZeros n h _ (by omega),blockJ] at a
  exact a.tr ((critical R p).prepend _)

theorem invalid (p : Block y h z) (q : h≤r) (w : W) (a : Nat) :
    Local R (X a (w++zeros r (i::y))) (fromRun (badprefix a w (r-h)) h z) := by
  have u := pushX R a (w++zeros r (i::y))
  have e : zeros a (i::(w++zeros r (i::y))) = badprefix a w (r-h) ++ zeros h (i::y) := by
    unfold badprefix
    rw [List.append_assoc,←cutZeros _ _ _ q,zeros_app]; rfl
  rw [e,blockJ] at u
  exact u.tr ((critical R p).prepend _)

theorem stableExit (p : Block y h z) (e : Pairs y) (l : Hard s) :
    ∃ Y, Local R (fromRun s h z) (C Y) ∧ Dark Y := by
  have q := (p.stable e).2
  have nl := npos y
  obtain ⟨v,d,m,r⟩ := upper R q p.pairs (h:=h) (by have := p.low;omega) (by omega) p.rem
  have k : h+6*N y-h ≤ 2*N (z++[i]) := by
    rw [q.N,p.N];omega
  exact m.strong l (r.odd k)

theorem lower (p : Block y h z) (k : ∀ {g u}, Block z g u → g<h) :
    ∃ Y, Local R (X h z) (C Y) ∧ Dark Y := by
  rcases splitB z (.inr p.last) with ⟨g,w,v⟩ | ⟨a,r,c,t,u,e,l,j,m,d⟩
  · have smaller := k v
    have h4 := p.min4.2.2 (by
      intro f
      subst y
      have := (p.unique .emp).1
      have := v.low
      omega)
    have g4 := v.min4.2.2 p.last.nz
    obtain ⟨Y,r,q⟩ := stableExit R v p.pairs (hardZ (n:=h-g) (by omega))
    exact ⟨Y,(overshoot R v smaller).tr r,q⟩
  · obtain ⟨cp,ev⟩ := d p.pairs
    have h2 := p.low
    have t2 := j.rem
    obtain ⟨Y,r',q⟩ := stableExit R j cp (hardBad h (r-t) (by omega) (by omega) l)
    rw [e]
    exact ⟨Y,(invalid R j m a h).tr r',q⟩

theorem carryD (p : Local R x (D y)) (e : y≠[]) (s : W) :
    Local R (B s ◁ x) (D (dd s y)) := by
  induction s with
  | nil => exact p
  | cons j s ih =>
    rw [bcons]
    have k : dd s y ≠ [] := by cases s <;> simp [dd,e]
    exact (ih.prepend _).tr (Kernel.pd _ _ k)

theorem lowerD (p : Block y h z) (k : ∀ {g u}, Block z g u → g<h) (l : s≠[]) :
    ∃ Y, Local R (fromRun s h z) (D (dd s Y)) ∧ Dark Y := by
  obtain ⟨Y,r,q⟩ := lower R p k
  obtain ⟨a,j,rfl⟩ := strip _ l
  have f := ((armStep R h (by have := p.low;omega) (I z) j).tr (r.prepend _)).tr (Kernel.lc _ _)
  have e (s : W) : dd (s++[j]) Y = dd s (o::(!j)::Y) := by
    induction s with
    | nil => rfl
    | cons _ _ ih => simp [dd,ih]
  refine ⟨Y,?_,q⟩
  unfold fromRun
  rw [end1,e]; exact carryD R f (by simp) _

theorem resolve (p : Block y h z) (l : s≠[]) (q : Local R x (fromRun s h z)) :
    Target R x := by
  by_cases test : ∃ g w, Block z g w ∧ h<g
  · obtain ⟨g,w,a,b⟩ := test
    obtain ⟨v,d,j,_⟩ := upper R a p.pairs (by have := p.low;omega) b p.rem
    obtain ⟨Y,r,t⟩ := j.weak l
    exact trgC (q.tr r).blank t
  · have k {g u} (p' : Block z g u) : g<h := by
      have e := p.change p'
      have f : ¬h<g := fun a => test ⟨g,u,p',a⟩
      omega
    obtain ⟨Y,r,t⟩ := lowerD R p k l
    exact trgD (q.tr r).blank t.1 t.2.1 t.2.2

theorem closure (x : Form) (hyp : Inv x) : ∃ y, R x y ∧ Inv y := by
  obtain ⟨a,b,rfl,q,f⟩ := hyp
  rcases splitB b (.inr f.1) with ⟨h,z,p⟩ | ⟨w,r,y,h,z,rfl,_,p,m,_⟩
  · by_cases k : a≤h
    · obtain ⟨v,sv,rv⟩ := evalX R p q k
      have l : h+1-a ≤ 2*N z := by rw [p.N];have := f.2 p;omega
      exact trgArm q rv.blank (sv.odd l)
    · have l : zeros (a-h) [] ≠ [] := by simp [zeros];omega
      exact resolve R p l (overshoot R p (by omega))
  · exact resolve R p (badne _ _ _) (invalid R p m w a)
end BB
#print axioms BB.closure
