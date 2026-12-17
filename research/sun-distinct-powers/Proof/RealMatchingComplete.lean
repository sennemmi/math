import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Signed, nonzero real matching, by peeling magnitude-ordered prefixes.
The two opposite pairs of length two are the sole obstruction. -/

namespace SunDistinctPowers.RealMatchingComplete

private def Fits (a b : List ℝ) (Q : ℝ → Prop) : Prop :=
  ∃ P : List (ℝ × ℝ), (P.map Prod.fst).Perm a ∧ (P.map Prod.snd).Perm b ∧
    (P.map (fun q => q.1*q.2)).Nodup ∧ ∀ q ∈ P, Q (q.1*q.2)

private abbrev Good (a b : List ℝ) := Fits a b (fun _ => True)

private theorem weaken {a b : List ℝ} {Q R : ℝ → Prop} (hf : Fits a b Q)
    (h : ∀ z, Q z → R z) : Fits a b R := by
  obtain ⟨P,ha,hb,hn,hQ⟩ := hf
  exact ⟨P,ha,hb,hn,fun q hq => h _ (hQ q hq)⟩

private theorem reorder {a a' b b' : List ℝ} {Q : ℝ → Prop} (hf : Fits a b Q)
    (hp : a.Perm a') (hr : b.Perm b') : Fits a' b' Q := by
  obtain ⟨P,ha,hb,hn,hQ⟩ := hf
  exact ⟨P,ha.trans hp,hb.trans hr,hn,hQ⟩

private theorem join {a b c d : List ℝ} {M : ℝ} (hp : Fits a b (fun z => |z| < M))
    (ht : Good c d) (hl : ∀ x ∈ c, ∀ y ∈ d, M ≤ |x*y|) :
    Good (a++c) (b++d) := by
  obtain ⟨P,hpa,hpb,hpn,hpm⟩ := hp
  obtain ⟨T,hta,htb,htn,_⟩ := ht
  refine ⟨P++T, by simpa using hpa.append hta, by simpa using hpb.append htb, ?_,
    fun _ _ => trivial⟩
  rw [List.map_append]
  change List.Pairwise (· ≠ ·) _
  rw [List.pairwise_append]
  refine ⟨hpn,htn,?_⟩
  intro x hx y hy hxy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  have h1 : t.1 ∈ c := hta.mem_iff.mp (List.mem_map_of_mem ht)
  have h2 : t.2 ∈ d := htb.mem_iff.mp (List.mem_map_of_mem ht)
  exact (hpm p hp).not_ge (hxy ▸ hl _ h1 _ h2)

private theorem singleton (a b : ℝ) {Q : ℝ → Prop} (h : Q (a*b)) : Fits [a] [b] Q := by
  refine ⟨[(a,b)], .refl _, .refl _, by simp, ?_⟩
  simpa using h

private theorem emptyGood : Good [] [] :=
  ⟨[],.refl _,.refl _,by simp,by simp⟩

private theorem nd3 {α : Type*} {a b c : α} (h1 : a≠b) (h2 : a≠c) (h3 : b≠c) :
    [a,b,c].Nodup := by simp [h1,h2,h3]
private theorem nd5 {α : Type*} {a b c d e : α}
    (h12 : a≠b) (h13 : a≠c) (h14 : a≠d) (h15 : a≠e) (h23 : b≠c)
    (h24 : b≠d) (h25 : b≠e) (h34 : c≠d) (h35 : c≠e) (h45 : d≠e) :
    [a,b,c,d,e].Nodup := by simp [h12,h13,h14,h15,h23,h24,h25,h34,h35,h45]

private theorem neqAbs {a b : ℝ} (h : |a| ≠ |b|) : a ≠ b :=
  fun he => h (congrArg abs he)

local macro "permute" : tactic => `(tactic| (rw [List.perm_iff_count]; intro z; simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil]; omega))

/-- The simultaneous pair is split.  Its two orientations have opposite signs
at the potentially colliding intermediate product. This also works backwards. -/
private theorem triple (a c u e : ℝ) (hae : a*e≠0)
    (h12 : |a| * |u| ≠ |a| * |e|) (h13 : |a| * |u| ≠ |c| * |u|) :
    Fits [a,-a,c] [u,-u,e]
      (fun z => |z| = |a| * |u| ∨ |z| = |a| * |e| ∨ |z| = |c| * |u|) := by
  classical
  by_cases h : -a*e = c*(-u)
  · have hn : a*e ≠ c*(-u) := by
      intro he
      apply hae
      rw [neg_mul] at h
      linarith
    refine ⟨[(a,e),(-a,u),(c,-u)], .refl _, by permute, ?_, ?_⟩
    · apply nd3
      · apply neqAbs; simpa only [abs_mul,abs_neg] using Ne.symm h12
      · exact hn
      · apply neqAbs; simpa only [abs_mul,abs_neg] using h13
    · simp [abs_mul]
  · refine ⟨[(a,u),(-a,e),(c,-u)], .refl _, by permute, ?_, ?_⟩
    · apply nd3
      · apply neqAbs; simpa only [abs_mul,abs_neg] using h12
      · apply neqAbs; simpa only [abs_mul,abs_neg] using h13
      · exact h
    · simp [abs_mul]

private theorem flip2 {z a b : ℝ} (hz : z≠0) (hab : |a| ≠ |b|) :
    (z≠a ∧ z≠b) ∨ (-z≠a ∧ -z≠b) := by
  by_cases h : z=a ∨ z=b
  · right
    rcases h with rfl | rfl
    · exact ⟨by intro he; apply hz; linarith, neqAbs (by simpa using hab)⟩
    · exact ⟨neqAbs (by simpa using Ne.symm hab), by intro he; apply hz; linarith⟩
  · exact Or.inl (not_or.mp h)

private theorem five (a c b u e v : ℝ)
    (hu : 0 < |u|) (ha : 0 < |a|) (hac : |a| < |c|) (hcb : |c| < |b|)
    (hue : |u| < |e|) (hev : |e| < |v|) :
    Good [a,-a,c,b,-b] [u,-u,e,v,-v] := by
  classical
  have hcv : 0 < |v| := hu.trans (hue.trans hev)
  have hb : 0 < |b| := ha.trans (hac.trans hcb)
  have h12 := mul_lt_mul_of_pos_left hue ha
  have h23 := (mul_lt_mul_of_pos_left hev ha).trans (mul_lt_mul_of_pos_right hac hcv)
  have h35 := mul_lt_mul_of_pos_right hcb hcv
  have h14 := mul_lt_mul_of_pos_right (hac.trans hcb) hu
  have h45 := mul_lt_mul_of_pos_left (hue.trans hev) hb
  have hf := flip2 (z:=b*(-u)) (a:=(-a)*e) (b:=c*v)
    (mul_ne_zero (abs_pos.mp hb) (neg_ne_zero.mpr (abs_pos.mp hu)))
    (by simpa only [abs_mul,abs_neg] using h23.ne)
  rcases hf with ⟨he,hc⟩ | ⟨he,hc⟩
  · refine ⟨[(a,u),(-a,e),(c,v),(b,-u),(-b,-v)], .refl _, by permute, ?_,
        fun _ _ => trivial⟩
    apply nd5 <;> first | exact Ne.symm he | exact Ne.symm hc |
      (apply neqAbs; simp only [abs_mul,abs_neg]; linarith)
  · have he' : -(b*(-u))=(-b)*(-u) := (neg_mul _ _).symm
    rw [he'] at he hc
    refine ⟨[(a,u),(-a,e),(c,v),(-b,-u),(b,-v)], by permute, by permute, ?_,
        fun _ _ => trivial⟩
    apply nd5 <;> first | exact Ne.symm he | exact Ne.symm hc |
      (apply neqAbs; simp only [abs_mul,abs_neg]; linarith)

private structure Valid (a : List ℝ) : Prop where
  ordered : a.Pairwise (fun x y => |x| ≤ |y|)
  nodup : a.Nodup
  nz : ∀ x ∈ a, x ≠ 0

private theorem Valid.tail {a : ℝ} {t : List ℝ} (v : Valid (a::t)) : Valid t :=
  ⟨v.ordered.tail, v.nodup.tail, fun x hx => v.nz x (.tail _ hx)⟩

private theorem Valid.low {a : ℝ} {t : List ℝ} (v : Valid (a::t)) (x : ℝ)
    (hx : x∈t) : |a| ≤ |x| := (List.pairwise_cons.mp v.ordered).1 _ hx

private theorem Valid.headpos {a : ℝ} {t : List ℝ} (v : Valid (a::t)) : 0 < |a| :=
  abs_pos.mpr (v.nz a (.head _))

private theorem Valid.nothead {a : ℝ} {t : List ℝ} (v : Valid (a::t)) :
    a∉t := (List.nodup_cons.mp v.nodup).1

private theorem Valid.opposite {a c : ℝ} {t : List ℝ} (v : Valid (a::c::t))
    (h : |a| = |c|) : c = -a := by
  rcases abs_eq_abs.mp h with he|he
  · exact False.elim (v.nothead (by simp [he]))
  · linarith

private theorem Valid.afterTwin {a c : ℝ} {t : List ℝ} (v : Valid (a:: -a::c::t)) :
    |a| < |c| := by
  apply lt_of_le_of_ne (v.low c (by simp))
  intro h
  rcases abs_eq_abs.mp h with he|he
  · exact v.nothead (by simp [he])
  · have : -a=c := by linarith
    exact v.tail.nothead (by simp [this])

private theorem Valid.beforeTwin {a c : ℝ} {t : List ℝ} (v : Valid (a::c:: -c::t)) :
    |a| < |c| := by
  apply lt_of_le_of_ne (v.low c (by simp))
  intro h
  rcases abs_eq_abs.mp h with he|he
  · exact v.nothead (by simp [he])
  · exact v.nothead (by simp [he])


private theorem forward (a c u e : ℝ) (ha : 0 < |a|) (hu : 0 < |u|)
    (hac : |a| < |c|) (hue : |u| < |e|) :
    Fits [a,-a,c] [u,-u,e] (fun z => |z| < |c| * |e|) := by
  have he := hu.trans hue
  have hc := ha.trans hac
  have h12 := mul_lt_mul_of_pos_left hue ha
  have h13 := mul_lt_mul_of_pos_right hac hu
  have h24 := mul_lt_mul_of_pos_right hac he
  have h34 := mul_lt_mul_of_pos_left hue hc
  apply weaken (triple a c u e (mul_ne_zero (abs_pos.mp ha) (abs_pos.mp he)) h12.ne h13.ne)
  intro z hz
  rcases hz with h|h|h <;> rw [h] <;> linarith

private theorem backward (a c u e : ℝ) (hc : 0 < |c|) (he : 0 < |e|) (hu : 0 < |u|)
    (hac : |a| < |c|) (hue : |u| < |e|) :
    Good [a,c,-c] [u,e,-e] := by
  classical
  have hf := triple c a e u (mul_ne_zero (abs_pos.mp hc) (abs_pos.mp hu))
    (mul_lt_mul_of_pos_left hue hc).ne' (mul_lt_mul_of_pos_right hac he).ne'
  exact reorder (weaken hf (fun _ _ => True.intro)) (by permute) (by permute)

private theorem Valid.inclusive {a : ℝ} {t : List ℝ} (h : Valid (a::t)) :
    ∀ x ∈ a::t, |a| ≤ |x| := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hh
  · rfl
  · exact h.low _ hh

private theorem absProdLower {a b x y : ℝ} (ha : |a| ≤ |x|) (hb : |b| ≤ |y|) :
    |a| * |b| ≤ |x*y| := by
  simpa only [abs_mul] using mul_le_mul ha hb (abs_nonneg _) (abs_nonneg _)

private def Bad (a b : List ℝ) := ∃ x y : ℝ, a=[x,-x] ∧ b=[y,-y]

private theorem assemble (A B : List ℝ) (VA : Valid A) (VB : Valid B)
    (hlen : A.length=B.length) (hn : ¬Bad A B) : Good A B := by
  cases A with
  | nil =>
    cases B with
    | nil => exact emptyGood
    | cons => simp at hlen
  | cons a A =>
    cases B with
    | nil => simp at hlen
    | cons u B =>
      cases A with
      | nil =>
        cases B with
        | nil => exact singleton a u True.intro
        | cons => simp at hlen
      | cons c A =>
        cases B with
        | nil => simp at hlen
        | cons e B =>
          have hac := VA.low c (.head _)
          have hue := VB.low e (.head _)
          by_cases hp : |a| = |c| ∧ |u| = |e|
          · have hc := VA.opposite hp.1
            have he := VB.opposite hp.2
            subst c
            subst e
            cases A with
            | nil =>
              cases B with
              | nil => exact (hn ⟨a,u,rfl,rfl⟩).elim
              | cons => simp at hlen
            | cons c A =>
              cases B with
              | nil => simp at hlen
              | cons e B =>
                have hac' := VA.afterTwin
                have hue' := VB.afterTwin
                by_cases bad : Bad A B
                · obtain ⟨b,v,rfl,rfl⟩ := bad
                  exact five a c b u e v VB.headpos VA.headpos hac' VA.tail.tail.beforeTwin
                    hue' VB.tail.tail.beforeTwin
                · have hg := assemble A B VA.tail.tail.tail VB.tail.tail.tail
                    (by simpa using hlen) bad
                  exact join (forward a c u e VA.headpos VB.headpos hac' hue') hg
                    (fun x hx y hy => absProdLower (VA.tail.tail.low x hx) (VB.tail.tail.low y hy))
          · by_cases bad : Bad (c::A) (e::B)
            · obtain ⟨t,v,ht,hv⟩ := bad
              simp only [List.cons.injEq] at ht hv
              obtain ⟨rfl,rfl⟩ := ht
              obtain ⟨rfl,rfl⟩ := hv
              exact backward a c u e VA.tail.headpos VB.tail.headpos VB.headpos
                VA.beforeTwin VB.beforeTwin
            · have hg := assemble (c::A) (e::B) VA.tail VB.tail (by simpa using hlen) bad
              have hlt : |a*u| < |c| * |e| := by
                rw [abs_mul]
                rcases lt_or_eq_of_le hac with h|h
                · exact (mul_lt_mul_of_pos_right h VB.headpos).trans_le
                    (mul_le_mul_of_nonneg_left hue (abs_nonneg c))
                · have h' : |u| < |e| := lt_of_le_of_ne hue (fun h' => hp ⟨h,h'⟩)
                  rw [h]
                  exact mul_lt_mul_of_pos_left h' VA.tail.headpos
              exact join (singleton a u hlt) hg
                (fun x hx y hy => absProdLower (VA.tail.inclusive _ hx) (VB.tail.inclusive _ hy))
termination_by A.length

private theorem same_of_image {α β : Type*} {f : α→β} {L : List α}
    (hn : (L.map f).Nodup) {p q : α} (hp : p∈L) (hq : q∈L) (he : f p=f q) : p=q := by
  exact List.inj_on_of_nodup_map hn hp hq he

private theorem sortedRep {n : ℕ} (w : Fin n→ℝ) (hw : Function.Injective w)
    (hn : ∀ i, w i≠0) : ∃ A : List ℝ, A.Perm (List.ofFn w) ∧ Valid A := by
  classical
  let r : ℝ→ℝ→Prop := fun x y => |x| ≤ |y|
  letI : Std.Total r := ⟨fun x y => le_total _ _⟩
  letI : IsTrans ℝ r := ⟨fun _ _ _ h g => le_trans h g⟩
  let A := (List.ofFn w).insertionSort r
  have hp : A.Perm (List.ofFn w) := List.perm_insertionSort r _
  refine ⟨A,hp,⟨List.pairwise_insertionSort r _,hp.nodup_iff.mpr (List.nodup_ofFn.mpr hw),?_⟩⟩
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hp.mem_iff.mp hx)
  exact hn i

/-- Lemma 1. Both signed lists may contain arbitrary opposite pairs. -/
theorem signed_real_matching {m : ℕ} (hm : 3≤m) (w x : Fin m → ℝ)
    (hw : Function.Injective w) (hx : Function.Injective x)
    (hw0 : ∀ i,w i≠0) (hx0 : ∀ i,x i≠0) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => w i*x (σ i)) := by
  classical
  obtain ⟨A,hA,VA⟩ := sortedRep w hw hw0
  obtain ⟨B,hB,VB⟩ := sortedRep x hx hx0
  have hlenA : A.length=m := hA.length_eq.trans List.length_ofFn
  have hlenB : B.length=m := hB.length_eq.trans List.length_ofFn
  have hn : ¬Bad A B := by
    rintro ⟨a,b,rfl,_⟩
    simp at hlenA
    omega
  obtain ⟨P,hwP,hxP,hprod,_⟩ := reorder
    (assemble A B VA VB (hlenA.trans hlenB.symm) hn) hA hB
  have cover : ∀ i : Fin m, ∃ j : Fin m, (w i,x j)∈P := by
    intro i
    have hmem := hwP.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    obtain ⟨⟨l,t⟩,ht,hl⟩ := List.mem_map.mp hmem
    change l=w i at hl
    subst l
    have hval : t∈List.ofFn x := hxP.mem_iff.mp (List.mem_map_of_mem ht)
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hval
    exact ⟨j,hj ▸ ht⟩
  choose σ hσ using cover
  have hI : Function.Injective σ := by
    intro i j h
    have hdup := hxP.nodup_iff.mpr (List.nodup_ofFn.mpr hx)
    exact hw (congrArg Prod.fst (same_of_image hdup (hσ i) (hσ j) (congrArg x h)))
  refine ⟨Equiv.ofBijective σ ⟨hI,Finite.surjective_of_injective hI⟩,?_⟩
  intro i j h
  exact hw (congrArg Prod.fst (same_of_image hprod (hσ i) (hσ j) h))

#print axioms signed_real_matching
end SunDistinctPowers.RealMatchingComplete

