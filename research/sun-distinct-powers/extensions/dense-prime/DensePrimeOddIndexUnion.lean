import DensePrimeOddIndexAnchors
import DensePrimeTwoHoleTransport
import Mathlib.Tactic.Abel

/-! Odd-index subgroup gluing. Vertices and colours are checked separately
against the three kinds of edge: core, diagonal block, and crossing edge.
Once their two exceptional core colours have been chosen, no other
compatibility conditions on the independently built diagonal blocks are
needed. The predicates allow any number of holes in the core. -/
namespace DensePrime.OddIndexUnion

variable {G : Type*} [AddCommGroup G]

def ColourUsed (E : G → G → Prop) (z : G) : Prop := ∃ x y, E x y ∧ x+y=z

structure RainbowGraph (R C : G → Prop) (E : G → G → Prop) : Prop where
  allowed : ∀ {x y}, E x y → R x ∧ C y
  row : ∀ {x}, R x → ∃! y, E x y
  col : ∀ {y}, C y → ∃! x, E x y
  colour : ∀ {x y x' y'}, E x y → E x' y' → x+y=x'+y' → x=x' ∧ y=y'

theorem graph_matching {a b c d : G} {E : G → G → Prop}
    (H : RainbowGraph (fun x => x≠a ∧ x≠b) (fun y => y≠c ∧ y≠d) E) :
    TwoHoleTransport.Matching (·+·) a b c d := by
  classical
  let f : TwoHoleTransport.Complement a b → TwoHoleTransport.Complement c d :=
    fun x => ⟨Classical.choose (H.row x.property).exists,
      (H.allowed (Classical.choose_spec (H.row x.property).exists)).2⟩
  have hf (x : TwoHoleTransport.Complement a b) : E x.val (f x).val :=
    Classical.choose_spec (H.row x.property).exists
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro x y hxy
    have e := congrArg Subtype.val hxy
    have hy : E y.val (f x).val := by rw [e]; exact hf y
    obtain ⟨z,_,Huniq⟩ := H.col (f x).property
    exact Subtype.ext ((Huniq _ (hf x)).trans (Huniq _ hy).symm)
  · intro y
    obtain ⟨x,hx,_⟩ := H.col y.property
    let t : TwoHoleTransport.Complement a b := ⟨x,(H.allowed hx).1⟩
    obtain ⟨z,_,Huniq⟩ := H.row t.property
    exact ⟨t,Subtype.ext ((Huniq _ (hf t)).trans (Huniq _ hx).symm)⟩
  · intro x y he
    exact Subtype.ext ((H.colour (hf x) (hf y) he).1)

section Quotient

variable {m : Nat}

private def next (j : (ZMod (2*m+1))) : (ZMod (2*m+1)) := if j = -1 then 1 else j+1

private theorem qOne (hm : 0<m) : (1:(ZMod (2*m+1))) ≠ 0 := by
  letI : NeZero (2*m+1) := ⟨by omega⟩
  intro H
  have H' := congrArg ZMod.val H
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1<2*m+1), ZMod.val_zero] at H'
  omega

private theorem next_ne (hm : 0<m) {j : (ZMod (2*m+1))} (hj : j≠0) : next j≠0 := by
  unfold next
  split
  · exact qOne hm
  · intro H
    rename_i hne
    apply hne
    linear_combination H

private theorem next_inj {j k : (ZMod (2*m+1))} (hj : j≠0) (hk : k≠0) (he : next j=next k) : j=k := by
  unfold next at he
  by_cases H : j=(-1:(ZMod (2*m+1))) <;> by_cases K : k=(-1:(ZMod (2*m+1)))
  · exact H.trans K.symm
  · rw [if_pos H,if_neg K] at he
    exact (hk (by linear_combination -he)).elim
  · rw [if_neg H,if_pos K] at he
    exact (hj (by linear_combination he)).elim
  · rw [if_neg H,if_neg K] at he
    linear_combination he

private theorem next_onto (hm : 0<m) {j : (ZMod (2*m+1))} (hj : j≠0) : ∃ k : (ZMod (2*m+1)), k≠0 ∧ next k=j := by
  by_cases he : j=1
  · refine ⟨-1,?_,by simp [next,he]⟩
    intro he'
    exact qOne hm (by linear_combination -he')
  · have hn : j-1≠(-1:(ZMod (2*m+1))) := by
      intro H
      exact hj (by linear_combination H)
    refine ⟨j-1,fun H => he (by linear_combination H),?_⟩
    unfold next
    rw [if_neg hn, sub_add_cancel]

private theorem mrel : (2:(ZMod (2*m+1)))*(m:(ZMod (2*m+1)))+1=0 := by
  have h := ZMod.natCast_self (2*m+1)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using h

private theorem double_inj : Function.Injective (fun j : (ZMod (2*m+1)) => j+j) := by
  intro j k e
  linear_combination -(m:(ZMod (2*m+1)))*e+(j-k)*(mrel (m:=m))

private theorem pivot {j : (ZMod (2*m+1))} (hn : j≠(-1:(ZMod (2*m+1)))) :
    j+next j=(j+1+m)+(j+1+m) := by
  rw [next,if_neg hn]
  linear_combination -(mrel (m:=m))

private theorem pivot_ne {j : (ZMod (2*m+1))} (jnot : j≠(m:(ZMod (2*m+1)))) : j+1+m≠0 := by
  intro e
  exact jnot (by linear_combination e-(mrel (m:=m)))

private theorem m_ne_zero (hm : 0<m) : (m:(ZMod (2*m+1)))≠0 := by
  intro e
  exact qOne hm (by linear_combination (mrel (m:=m))-2*e)

private theorem m_ne_neg (hm : 0<m) : (m:(ZMod (2*m+1)))≠-1 := by
  intro e
  exact qOne hm (by linear_combination 2*e-(mrel (m:=m)))

private theorem next_m (hm : 0<m) : next (m:(ZMod (2*m+1)))=(m:(ZMod (2*m+1)))+1 := by
  rw [next,if_neg (m_ne_neg hm)]

private theorem next_neg : next (-1:(ZMod (2*m+1)))=1 := by simp [next]

/-- Glue a supplied matching on the zero fibre to simultaneous one-hole
skeletons on all other fibres, obtaining a full matching off the original
holes. The exceptional crossing edges use two distinct missing core colours. -/
theorem glue (hm : 0<m) (Q : G →+ (ZMod (2*m+1))) (A B : (ZMod (2*m+1)) → G)
    (hA : ∀ j, Q (A j)=j) (hB : ∀ j, Q (B j)=j)
    (s z₁ z₂ : G) (hz₁ : Q z₁=0) (hz₂ : Q z₂=0) (hzz : z₁≠z₂)
    (ha₁ : B ((m:(ZMod (2*m+1)))+1)=z₁-A (m:(ZMod (2*m+1)))) (ha₂ : B 1=z₂-A (-1))
    (recB : ∀ j, j≠1 → j≠(m:(ZMod (2*m+1)))+1 → B j=B (j+m)+A (j+m)-A (j-1)+s)
    (R C : G → Prop) (core : G → G → Prop) (block : (ZMod (2*m+1)) → G → G → Prop)
    (Hc : RainbowGraph (fun x => Q x=0 ∧ R x) (fun y => Q y=0 ∧ C y) core)
    (H₁ : ¬ColourUsed core z₁) (H₂ : ¬ColourUsed core z₂)
    (Hb : ∀ j, j≠0 → RainbowGraph (fun x => Q x=j ∧ x≠A j)
      (fun y => Q y=j ∧ y≠B j) (block j))
    (Hb' : ∀ j, j≠0 → ¬ColourUsed (block j) (A j+B j+s)) :
    ∃ E : G → G → Prop,
      RainbowGraph (fun x => Q x=0 → R x) (fun y => Q y=0 → C y) E := by
  classical
  let E : G → G → Prop := fun x y => core x y ∨ (∃ j, j≠0 ∧ block j x y) ∨
    ∃ j : (ZMod (2*m+1)), j≠0 ∧ x=A j ∧ y=B (next j)
  refine ⟨E,?_⟩
  have hr {x y : G} (he : core x y) : Q x=0 := (Hc.allowed he).1.1
  have hc {x y : G} (he : core x y) : Q y=0 := (Hc.allowed he).2.1
  have br {j : (ZMod (2*m+1))} {x y : G} (hj : j≠0) (he : block j x y) : Q x=j := ((Hb _ hj).allowed he).1.1
  have bc {j : (ZMod (2*m+1))} {x y : G} (hj : j≠0) (he : block j x y) : Q y=j := ((Hb _ hj).allowed he).2.1
  have cz {x y : G} (he : core x y) : Q (x+y)=0 := by rw [map_add, hr he,hc he,zero_add]
  have bz {j : (ZMod (2*m+1))} {x y : G} (hj : j≠0) (he : block j x y) : Q (x+y)=j+j := by rw [map_add, br hj he,bc hj he]
  have cross_q (j : (ZMod (2*m+1))) : Q (A j+B (next j))=j+next j := by rw [map_add,hA,hB]
  have cross_one : A (m:(ZMod (2*m+1)))+B (next (m:(ZMod (2*m+1))))=z₁ := by rw [next_m hm,ha₁]; abel
  have cross_two : A (-1:(ZMod (2*m+1)))+B (next (-1:(ZMod (2*m+1))))=z₂ := by rw [next_neg,ha₂]; abel
  have cross_normal {j : (ZMod (2*m+1))} (hj : j≠0) (hn : j≠(-1:(ZMod (2*m+1)))) (hnot : j≠(m:(ZMod (2*m+1)))) :
      A j+B (next j)=A (j+1+m)+B (j+1+m)+s := by
    have h1 : j+1≠1 := by intro H; exact hj (by linear_combination H)
    have h2 : j+1≠(m:(ZMod (2*m+1)))+1 := by intro H; exact hnot (by linear_combination H)
    rw [next,if_neg hn,recB _ h1 h2]
    simp only [add_sub_cancel_right]
    abel
  have cross_core_no {j : (ZMod (2*m+1))} (hj : j≠0) {x y : G} (he : core x y) :
      x+y≠A j+B (next j) := by
    intro hxy
    by_cases hmj : j=(m:(ZMod (2*m+1)))
    · rw [hmj,cross_one] at hxy
      exact H₁ ⟨x,y,he,hxy⟩
    by_cases hnj : j=(-1:(ZMod (2*m+1)))
    · rw [hnj,cross_two] at hxy
      exact H₂ ⟨x,y,he,hxy⟩
    have e := congrArg Q hxy
    rw [cz he,cross_q,pivot hnj] at e
    apply pivot_ne hmj
    apply double_inj
    simpa only [zero_add] using e.symm
  have cross_block_no {i j : (ZMod (2*m+1))} (hi : i≠0) (hj : j≠0) {x y : G} (he : block i x y) :
      x+y≠A j+B (next j) := by
    intro hxy
    have e := congrArg Q hxy
    rw [bz hi he] at e
    by_cases hmj : j=(m:(ZMod (2*m+1)))
    · rw [hmj,cross_one,hz₁] at e
      exact hi (double_inj (by simpa only [zero_add] using e))
    by_cases hnj : j=(-1:(ZMod (2*m+1)))
    · rw [hnj,cross_two,hz₂] at e
      exact hi (double_inj (by simpa only [zero_add] using e))
    rw [cross_q,pivot hnj] at e
    have ei := double_inj e
    rw [cross_normal hj hnj hmj,←ei] at hxy
    exact Hb' i hi ⟨x,y,he,hxy⟩
  have cross_inj {i j : (ZMod (2*m+1))} (e : A i+B (next i)=A j+B (next j)) : i=j := by
    have loc (k : (ZMod (2*m+1))) (kn : k≠(-1:(ZMod (2*m+1)))) (km : k≠(m:(ZMod (2*m+1)))) (hz : Q (A k+B (next k))=0) : False := by
      rw [cross_q,pivot kn] at hz
      apply pivot_ne km
      apply double_inj
      simpa only [zero_add] using hz
    by_cases him : i=(m:(ZMod (2*m+1)))
    · subst i
      rw [cross_one] at e
      by_cases hjm : j=(m:(ZMod (2*m+1)))
      · exact hjm.symm
      by_cases hjn : j=(-1:(ZMod (2*m+1)))
      · rw [hjn,cross_two] at e
        exact (hzz e).elim
      exact (loc _ hjn hjm (by rw [←e,hz₁])).elim
    by_cases hin : i=(-1:(ZMod (2*m+1)))
    · subst i
      rw [cross_two] at e
      by_cases hjm : j=(m:(ZMod (2*m+1)))
      · rw [hjm,cross_one] at e
        exact (hzz e.symm).elim
      by_cases hjn : j=(-1:(ZMod (2*m+1)))
      · exact hjn.symm
      exact (loc _ hjn hjm (by rw [←e,hz₂])).elim
    by_cases hjm : j=(m:(ZMod (2*m+1)))
    · rw [hjm,cross_one] at e
      exact (loc _ hin him (by rw [e,hz₁])).elim
    by_cases hjn : j=(-1:(ZMod (2*m+1)))
    · rw [hjn,cross_two] at e
      exact (loc _ hin him (by rw [e,hz₂])).elim
    have h := congrArg Q e
    rw [cross_q,cross_q,pivot hin,pivot hjn] at h
    have h' := double_inj h
    linear_combination h'
  constructor
  · intro x y he
    rcases he with xyc | ⟨j,hj,hxy⟩ | ⟨j,hj,rfl,rfl⟩
    · exact ⟨fun _ => (Hc.allowed xyc).1.2,fun _ => (Hc.allowed xyc).2.2⟩
    · exact ⟨fun h => (hj ((br hj hxy).symm.trans h)).elim,
        fun h => (hj ((bc hj hxy).symm.trans h)).elim⟩
    · refine ⟨fun h => (hj ((hA j).symm.trans h)).elim,?_⟩
      exact fun h => (next_ne hm hj ((hB _).symm.trans h)).elim
  · intro x hx
    by_cases h0 : Q x=0
    · obtain ⟨y,hey,uniq⟩ := Hc.row ⟨h0,hx h0⟩
      refine ⟨y,Or.inl hey,?_⟩
      rintro y' (he | ⟨j,hj,he⟩ | ⟨j,hj,he,-⟩)
      · exact uniq _ he
      · exact (hj ((br hj he).symm.trans h0)).elim
      · exact (hj ((hA j).symm.trans ((congrArg Q he).symm.trans h0))).elim
    · let j := Q x
      by_cases hxA : x=A j
      · refine ⟨B (next j),Or.inr (Or.inr ⟨j,h0,hxA,rfl⟩),?_⟩
        rintro y (he | ⟨i,hi,he⟩ | ⟨i,_,hai,hby⟩)
        · exact (h0 (hr he)).elim
        · have hji : j=i := br hi he
          exact (((Hb i hi).allowed he).1.2 (hxA.trans (congrArg A hji))).elim
        · have hi : Q x=i := (congrArg Q hai).trans (hA i)
          simpa only [←hi] using hby
      · obtain ⟨y,hey,uniq⟩ := (Hb j h0).row ⟨rfl,hxA⟩
        refine ⟨y,Or.inr (Or.inl ⟨j,h0,hey⟩),?_⟩
        rintro y' (he | ⟨i,hi,he⟩ | ⟨i,_,hei,-⟩)
        · exact (h0 (hr he)).elim
        · have e : j=i := br hi he
          apply uniq
          rwa [e]
        · have hi : Q x=i := (congrArg Q hei).trans (hA i)
          exact (hxA (hei.trans (congrArg A hi.symm))).elim
  · intro y hy
    by_cases h0 : Q y=0
    · obtain ⟨x,hex,uniq⟩ := Hc.col ⟨h0,hy h0⟩
      refine ⟨x,Or.inl hex,?_⟩
      rintro x' (he | ⟨j,hj,he⟩ | ⟨j,hj,_,he⟩)
      · exact uniq _ he
      · exact (hj ((bc hj he).symm.trans h0)).elim
      · exact (next_ne hm hj ((hB _).symm.trans ((congrArg Q he).symm.trans h0))).elim
    · let j := Q y
      by_cases hyB : y=B j
      · obtain ⟨k,hk,hkj⟩ := next_onto hm h0
        refine ⟨A k,Or.inr (Or.inr ⟨k,hk,rfl,hyB.trans (congrArg B hkj.symm)⟩),?_⟩
        rintro x (he | ⟨i,hi,he⟩ | ⟨i,hi,hax,hbi⟩)
        · exact (h0 (hc he)).elim
        · have hji : j=i := bc hi he
          exact (((Hb i hi).allowed he).2.2 (hyB.trans (congrArg B hji))).elim
        · have hji : j=next i := (congrArg Q hbi).trans (hB _)
          exact hax.trans (congrArg A (next_inj hi hk (hji.symm.trans hkj.symm)))
      · obtain ⟨x,hex,uniq⟩ := (Hb j h0).col ⟨rfl,hyB⟩
        refine ⟨x,Or.inr (Or.inl ⟨j,h0,hex⟩),?_⟩
        rintro x' (he | ⟨i,hi,he⟩ | ⟨i,_,_,hei⟩)
        · exact (h0 (hc he)).elim
        · have e : j=i := bc hi he
          apply uniq
          rwa [e]
        · have e : j=next i := (congrArg Q hei).trans (hB _)
          exact (hyB (hei.trans (congrArg B e.symm))).elim
  · intro x y x' y' e e' ee
    rcases e with e | ⟨i,hi,e⟩ | ⟨i,hi,rfl,rfl⟩ <;>
      rcases e' with e' | ⟨j,hj,e'⟩ | ⟨j,hj,rfl,rfl⟩
    · exact Hc.colour e e' ee
    · have h := congrArg Q ee
      rw [cz e,bz hj e'] at h
      exact (hj (double_inj (by simpa only [zero_add] using h.symm))).elim
    · exact (cross_core_no hj e ee).elim
    · have h := congrArg Q ee
      rw [bz hi e,cz e'] at h
      exact (hi (double_inj (by simpa only [zero_add] using h))).elim
    · have h := congrArg Q ee
      rw [bz hi e,bz hj e'] at h
      have eq := double_inj h
      subst j
      exact (Hb i hi).colour e e' ee
    · exact (cross_block_no hi hj e ee).elim
    · exact (cross_core_no hi e' ee.symm).elim
    · exact (cross_block_no hj hi e' ee.symm).elim
    · have h := cross_inj ee
      subst j
      exact ⟨rfl,rfl⟩

/-- Anchors can be solved before choosing the diagonal one-hole skeletons.
Surjectivity is needed only to choose row anchors in the fibres. -/
theorem extend (hm : 0<m) (Q : G →+ (ZMod (2*m+1))) (hQ : Function.Surjective Q)
    (s z₁ z₂ : G) (hs : Q s=0) (hz₁ : Q z₁=0) (hz₂ : Q z₂=0) (hzz : z₁≠z₂)
    (R C : G → Prop) (core : G → G → Prop)
    (Hc : RainbowGraph (fun x => Q x=0 ∧ R x) (fun y => Q y=0 ∧ C y) core)
    (H₁ : ¬ColourUsed core z₁) (H₂ : ¬ColourUsed core z₂)
    (oneHole : ∀ (j : (ZMod (2*m+1))) (a b : G), Q a=j → Q b=j →
      ∃ E : G → G → Prop, RainbowGraph (fun x => Q x=j ∧ x≠a) (fun y => Q y=j ∧ y≠b) E ∧
      ¬ColourUsed E (a+b+s)) :
    ∃ E : G → G → Prop,
      RainbowGraph (fun x => Q x=0 → R x) (fun y => Q y=0 → C y) E := by
  classical
  choose A hA using hQ
  obtain ⟨B,hB,b₁,b₂,hr⟩ := OddIndexAnchors.two_anchors hm Q A hA s z₁ z₂ hs hz₁ hz₂
  choose block hblock using fun j => oneHole j (A j) (B j) (hA j) (hB j)
  exact glue hm Q A B hA hB s z₁ z₂ hz₁ hz₂ hzz b₁ b₂ hr R C core block Hc H₁ H₂
    (fun j _ => (hblock j).1) (fun j _ => (hblock j).2)

end Quotient

#print axioms graph_matching
#print axioms glue
#print axioms extend

end DensePrime.OddIndexUnion
