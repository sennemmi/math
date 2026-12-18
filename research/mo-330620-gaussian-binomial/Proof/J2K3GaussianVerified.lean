import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace QWordSwitch

def jump (a b : ℤ) (x : Bool) : ℤ := if x then b-a else -a

def net (a b : ℤ) : List Bool → ℤ
  | [] => 0
  | x :: ws => jump a b x + net a b ws

def runningSum (a b h : ℤ) : List Bool → ℤ
  | [] => 0
  | x :: ws =>
    let h' := h + jump a b x
    h' + runningSum a b h' ws

theorem net_append (a b : ℤ) (xs ys : List Bool) :
    net a b (xs++ys) = net a b xs + net a b ys := by
  induction xs with
  | nil => simp [net]
  | cons x xs ih => simp only [List.cons_append, net, ih, add_assoc]

theorem run_append (a b h : ℤ) (xs ys : List Bool) :
    runningSum a b h (xs++ys) =
      runningSum a b h xs + runningSum a b (h+net a b xs) ys := by
  induction xs generalizing h with
  | nil => simp [runningSum, net]
  | cons x xs ih =>
    simp only [List.cons_append, runningSum, net, ih, add_assoc]

theorem sum_splice (a b : ℤ) (ap asuf bp bsuf : List Bool)
    (hcut : net a b ap = net a b bp) :
    runningSum a b 0 (ap++asuf)+runningSum a b 0 (bp++bsuf) =
    runningSum a b 0 (ap++bsuf)+runningSum a b 0 (bp++asuf) := by
  simp only [run_append, zero_add, hcut]
  ring

def switch (A B : List Bool) (p q : ℕ) : List Bool × List Bool :=
  (A.take p ++ B.drop q, B.take q ++ A.drop p)

theorem take_split {α : Type} (l r : List α) : (l++r).take l.length = l := by simp

theorem drop_split {α : Type} (l r : List α) : (l++r).drop l.length = r := by simp

theorem switch_involutive (A B : List Bool) (p q : ℕ)
    (hp : p ≤ A.length) (hq : q ≤ B.length) :
    switch (switch A B p q).1 (switch A B p q).2 p q = (A,B) := by
  have hP : (A.take p).length=p := by simp [Nat.min_eq_left hp]
  have hQ : (B.take q).length=q := by simp [Nat.min_eq_left hq]
  have ha := take_split (A.take p) (B.drop q)
  have hb := take_split (B.take q) (A.drop p)
  have hc := drop_split (A.take p) (B.drop q)
  have hd := drop_split (B.take q) (A.drop p)
  simp only [hP] at ha hc
  simp only [hQ] at hb hd
  simp only [switch, ha, hb, hc, hd, List.take_append_drop]

theorem switch_center (a b : ℤ) (A B : List Bool) (p q : ℕ)
    (h : net a b (A.take p) = net a b (B.take q)) :
    runningSum a b 0 A + runningSum a b 0 B =
      runningSum a b 0 (switch A B p q).1 + runningSum a b 0 (switch A B p q).2 := by
  simpa only [List.take_append_drop, switch] using
    sum_splice a b (A.take p) (A.drop p) (B.take q) (B.drop q) h

theorem first_crossing_pos (f : ℕ → ℤ) (N : ℕ)
    (h0 : 0 < f 0) (hN : f N < 0)
    (hstep : ∀ t < N, f t ≤ f (t+1) + 1) :
    ∃ t, 0 < t ∧ t < N ∧ f t = 0 ∧ ∀ s < t, f s ≠ 0 := by
  classical
  let h : ∃ t, f t ≤ 0 := ⟨N, le_of_lt hN⟩
  let k := Nat.find h
  have hk : f k ≤ 0 := Nat.find_spec h
  have hkN : k ≤ N := Nat.find_min' h (le_of_lt hN)
  have hkn : 0 < k := by
    by_contra! hh
    have he : k=0 := by omega
    rw [he] at hk
    omega
  have he : k-1+1=k := by omega
  have hprev : ¬ f (k-1) ≤ 0 := Nat.find_min h (by
    change k-1 < k
    omega)
  have hf := hstep (k-1) (by omega)
  rw [he] at hf
  have hfk : f k = 0 := by omega
  have hklt : k < N := by
    by_contra! hh
    have hkn2 : k=N := by omega
    rw [hkn2] at hfk
    omega
  refine ⟨k,hkn,hklt,hfk,?_⟩
  intro t ht hzero
  have ha : ¬ f t ≤ 0 := Nat.find_min h ht
  omega

theorem first_crossing (f : ℕ → ℤ) (N : ℕ)
    (hs : (0 < f 0 ∧ f N < 0) ∨ (f 0 < 0 ∧ 0 < f N))
    (hlo : ∀ t < N, f t ≤ f (t+1) + 1)
    (hhi : ∀ t < N, f (t+1) ≤ f t + 1) :
    ∃ t, 0 < t ∧ t < N ∧ f t = 0 ∧ ∀ s < t, f s ≠ 0 := by
  rcases hs with hp | hn
  · exact first_crossing_pos f N hp.1 hp.2 hlo
  · obtain ⟨t, ht, hN, hz, hmin⟩ := first_crossing_pos (fun k => -f k) N
      (by omega) (by omega) (fun t ht => by have h := hhi t ht; omega)
    refine ⟨t,ht,hN,by omega,?_⟩
    intro s hs hzero
    apply hmin s hs
    simp [hzero]

theorem first_recovered (f g : ℕ → ℤ) (t : ℕ)
    (hfirst : f t = 0 ∧ ∀ s < t, f s ≠ 0)
    (hprefix : ∀ s ≤ t, g s = f s) :
    g t = 0 ∧ ∀ s < t, g s ≠ 0 := by
  constructor
  · rw [hprefix t le_rfl, hfirst.1]
  · intro s hs
    rw [hprefix s (le_of_lt hs)]
    exact hfirst.2 s hs

#print axioms switch_involutive
#print axioms switch_center
#print axioms first_crossing
def onesZ : List Bool → ℤ
  | [] => 0
  | x :: xs => (if x then 1 else 0) + onesZ xs

def inversions : List Bool → ℤ
  | [] => 0
  | x :: xs => (if x then (xs.length : ℤ)-onesZ xs else 0) + inversions xs

theorem ones_append (xs ys : List Bool) : onesZ (xs++ys) = onesZ xs + onesZ ys := by
  induction xs with
  | nil => simp [onesZ]
  | cons x xs ih => simp only [List.cons_append, onesZ, ih, add_assoc]

theorem net_formula (a b : ℤ) (xs : List Bool) :
    net a b xs = b*onesZ xs - a*xs.length := by
  induction xs with
  | nil => simp [net, onesZ]
  | cons x xs ih =>
    cases x <;> simp [net, jump, onesZ, ih] <;> ring

theorem area_formula (a b h : ℤ) (xs : List Bool) :
    2*runningSum a b h xs =
      b*(2*inversions xs - onesZ xs*((xs.length : ℤ)-onesZ xs)) +
      (b*onesZ xs-a*xs.length)*(xs.length+1)+2*h*xs.length := by
  induction xs generalizing h with
  | nil => simp [runningSum, inversions, onesZ]
  | cons x xs ih =>
    have ha : 2*runningSum a b h (x::xs) =
        2*(h+jump a b x)+2*runningSum a b (h+jump a b x) xs := by
      simp only [runningSum]
      ring
    rw [ha, ih]
    cases x <;> simp [jump, inversions, onesZ] <;> ring

theorem balanced_area (a b : ℤ) (xs : List Bool) (hbal : b*onesZ xs=a*xs.length) :
    2*runningSum a b 0 xs =
      b*(2*inversions xs - onesZ xs*((xs.length : ℤ)-onesZ xs)) := by
  rw [area_formula, hbal]
  ring

theorem ones_take_step (xs : List Bool) (t : ℕ) :
    0 ≤ onesZ (xs.take (t+1))-onesZ (xs.take t) ∧
    onesZ (xs.take (t+1))-onesZ (xs.take t) ≤ 1 := by
  induction t generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [onesZ]
    | cons x xs =>
      cases x <;> simp [onesZ]
  | succ t ih =>
    cases xs with
    | nil => simp [onesZ]
    | cons x xs =>
      have he : onesZ ((x::xs).take (t+1+1))-onesZ ((x::xs).take (t+1)) =
          onesZ (xs.take (t+1))-onesZ (xs.take t) := by
        simp only [List.take_succ_cons, onesZ]
        ring
      rw [he]
      exact ih xs

def diff (a : ℤ) (b : ℕ) (A B : List Bool) (t : ℕ) : ℤ :=
  onesZ (A.take (b+t))-onesZ (B.take t)-a

theorem word_cross (a : ℤ) (b : ℕ) (A B : List Bool)
    (hlenA : A.length=2*b) (ha : onesZ A=2*a)
    (h : (0<onesZ (A.take b)-a ∧ 0<onesZ (B.take b)-a) ∨
      (onesZ (A.take b)-a<0 ∧ onesZ (B.take b)-a<0)) :
    ∃ t, 0<t ∧ t<b ∧ diff a b A B t=0 ∧ ∀ s<t, diff a b A B s≠0 := by
  have h0 : diff a b A B 0=onesZ (A.take b)-a := by simp [diff,onesZ]
  have hb : diff a b A B b=-(onesZ (B.take b)-a) := by
    have he : b+b=A.length := by omega
    rw [diff,he,List.take_length,ha]
    ring
  have hsteps (t : ℕ) : diff a b A B t ≤ diff a b A B (t+1)+1 ∧
      diff a b A B (t+1) ≤ diff a b A B t + 1 := by
    have hA := ones_take_step A (b+t)
    have hB := ones_take_step B t
    unfold diff
    rw [←Nat.add_assoc]
    omega
  apply first_crossing _ b
  · rw [h0,hb]
    omega
  · intro t _
    exact (hsteps t).1
  · intro t _
    exact (hsteps t).2

theorem ones_drop_split (A : List Bool) (p : ℕ) :
    onesZ (A.take p)+onesZ (A.drop p)=onesZ A := by
  rw [←ones_append,List.take_append_drop]

theorem switch_counts (a : ℤ) (b : ℕ) (A B : List Bool) (t : ℕ)
    (hlenA : A.length=2*b) (hlenB : B.length=2*b)
    (ha : onesZ A=2*a) (hb : onesZ B=2*a) (ht : t≤b)
    (hdiff : diff a b A B t=0) :
    let L := (switch A B (b+t) t).1
    let S := (switch A B (b+t) t).2
    L.length=3*b ∧ S.length=b ∧ onesZ L=3*a ∧ onesZ S=a := by
  have hp : b+t≤A.length := by omega
  have hq : t≤B.length := by omega
  have hA := ones_drop_split A (b+t)
  have hB := ones_drop_split B t
  unfold diff at hdiff
  simp only [switch, List.length_append, List.length_take, List.length_drop,
    min_eq_left hp,min_eq_left hq, ones_append]
  omega

theorem switch_balanced_area (a : ℤ) (b : ℕ) (A B : List Bool) (t : ℕ)
    (hlenA : A.length=2*b) (hlenB : B.length=2*b)
    (ha : onesZ A=2*a) (hb : onesZ B=2*a) (ht : t≤b)
    (hdiff : diff a b A B t=0) (hbpos : 0<b) :
    let L := (switch A B (b+t) t).1
    let S := (switch A B (b+t) t).2
    2*(inversions L+inversions S) =
      2*(inversions A+inversions B)+2*a*((b : ℤ)-a) := by
  let L := (switch A B (b+t) t).1
  let S := (switch A B (b+t) t).2
  change 2*(inversions L+inversions S) =
    2*(inversions A+inversions B)+2*a*((b : ℤ)-a)
  obtain ⟨hL,hS,hoL,hoS⟩ := switch_counts a b A B t hlenA hlenB ha hb ht hdiff
  change L.length=3*b at hL
  change S.length=b at hS
  change onesZ L=3*a at hoL
  change onesZ S=a at hoS
  have hp : b+t≤A.length := by omega
  have hq : t≤B.length := by omega
  have hones : onesZ (A.take (b+t))=onesZ (B.take t)+a := by unfold diff at hdiff; omega
  have hcut : net a b (A.take (b+t)) = net a b (B.take t) := by
    rw [net_formula,net_formula,List.length_take,List.length_take,min_eq_left hp,min_eq_left hq,hones]
    push_cast
    ring
  have hh := switch_center a b A B (b+t) t hcut
  change runningSum a b 0 A+runningSum a b 0 B =
    runningSum a b 0 L+runningSum a b 0 S at hh
  have hbalA : (b : ℤ)*onesZ A=a*A.length := by rw [ha,hlenA]; push_cast; ring
  have hbalB : (b : ℤ)*onesZ B=a*B.length := by rw [hb,hlenB]; push_cast; ring
  have hbalL : (b : ℤ)*onesZ L=a*L.length := by rw [hoL,hL]; push_cast; ring
  have hbalS : (b : ℤ)*onesZ S=a*S.length := by rw [hoS,hS]; ring
  have hmult := congrArg (fun z : ℤ => 2*z) hh
  simp only [mul_add] at hmult
  rw [balanced_area a b A hbalA,balanced_area a b B hbalB,
      balanced_area a b L hbalL,balanced_area a b S hbalS,ha,hb,hoL,hoS,hlenA,hlenB,hL,hS] at hmult
  push_cast at hmult
  have he : (b : ℤ) * (2*(inversions L+inversions S)-
        (2*(inversions A+inversions B)+2*a*((b : ℤ)-a))) = 0 := by
    linear_combination -hmult
  have hn : (b : ℤ)≠0 := by omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)

#print axioms word_cross
#print axioms switch_balanced_area
theorem prefix_first {α : Type} (xs ys : List α) (p : ℕ) (hp : p≤xs.length) :
    (xs++ys).take p=xs.take p := by
  induction p generalizing xs with
  | zero => simp
  | succ p ih =>
    cases xs with
    | nil => simp at hp
    | cons x xs =>
      have h : p≤xs.length := by simpa using hp
      simp only [List.cons_append,List.take_succ_cons,ih _ h]

theorem prefix_take_take {α : Type} (xs : List α) (p q : ℕ) (h : p≤q) :
    (xs.take q).take p=xs.take p := by
  induction p generalizing q xs with
  | zero => simp
  | succ p ih =>
    cases q with
    | zero => omega
    | succ q =>
      cases xs with
      | nil => simp
      | cons x xs =>
        simp only [List.take_succ_cons, ih xs q (by omega)]

theorem prefix_shift {α : Type} (xs ys : List α) (n : ℕ) :
    (xs++ys).take (xs.length+n)=xs++ys.take n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons, Nat.succ_add, List.take_succ_cons, ih]

theorem prefix_add {α : Type} (xs : List α) (p q : ℕ) :
    xs.take (p+q)=xs.take p++(xs.drop p).take q := by
  induction p generalizing xs with
  | zero => simp
  | succ p ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [Nat.succ_add,List.take_succ_cons,List.drop_succ_cons,List.cons_append,ih]

theorem switch_prefix_diff (a : ℤ) (b : ℕ) (A B : List Bool) (t s : ℕ)
    (hp : b+t≤A.length) (hq : t≤B.length) (hs : s≤t) :
    diff a b (switch A B (b+t) t).1 (switch A B (b+t) t).2 s = diff a b A B s := by
  have hp' : (A.take (b+t)).length=b+t := by simp [min_eq_left hp]
  have hq' : (B.take t).length=t := by simp [min_eq_left hq]
  simp only [diff,switch]
  rw [prefix_first _ _ _ (by rw [hp']; omega), prefix_first _ _ _ (by rw [hq']; omega)]
  rw [prefix_take_take _ _ _ (by omega), prefix_take_take _ _ _ hs]

theorem switch_long_markers (a : ℤ) (b : ℕ) (A B : List Bool) (t : ℕ)
    (hlenA : A.length=2*b) (hlenB : B.length=2*b) (ht : t≤b)
    (hd : diff a b A B t=0) :
    let L := (switch A B (b+t) t).1
    onesZ (L.take b)-a = onesZ (A.take b)-a ∧
      onesZ (L.take (2*b))-2*a = onesZ (B.take b)-a := by
  have hp : b+t≤A.length := by omega
  have hp' : (A.take (b+t)).length=b+t := by simp [min_eq_left hp]
  have hindex : (A.take (b+t)).length+(b-t)=2*b := by rw [hp']; omega
  have hindex2 : t+(b-t)=b := by omega
  have h2 := congrArg onesZ (prefix_add B t (b-t))
  rw [hindex2,ones_append] at h2
  unfold diff at hd
  simp only [switch]
  constructor
  · rw [prefix_first _ _ _ (by rw [hp']; omega), prefix_take_take A b (b+t) (by omega)]
  · rw [←hindex,prefix_shift,ones_append]
    omega

theorem switch_recover_first (a : ℤ) (b : ℕ) (A B : List Bool) (t : ℕ)
    (hp : b+t≤A.length) (hq : t≤B.length)
    (hfirst : diff a b A B t=0 ∧ ∀ s<t, diff a b A B s≠0) :
    let p := switch A B (b+t) t
    diff a b p.1 p.2 t=0 ∧ ∀ s<t, diff a b p.1 p.2 s≠0 := by
  exact first_recovered _ _ t hfirst (fun s hs => switch_prefix_diff a b A B t s hp hq hs)

#print axioms switch_long_markers
#print axioms switch_recover_first
abbrev Word (a : ℤ) (b t : ℕ) :=
  {w : List Bool // w.length=t*b ∧ onesZ w=(t:ℤ)*a}

def mid (a : ℤ) (b : ℕ) (w : List Bool) : ℤ := onesZ (w.take b)-a

def mid₂ (a : ℤ) (b : ℕ) (w : List Bool) : ℤ := onesZ (w.take (2*b))-2*a

abbrev Payload (a : ℤ) (b : ℕ) := Word a b 1
abbrev Active (a : ℤ) (b : ℕ) := {w : Word a b 2 // mid a b w.1≠0}
abbrev Double (a : ℤ) (b : ℕ) :=
  {w : Word a b 3 // mid a b w.1≠0 ∧ mid₂ a b w.1≠0}

def weight (a : ℤ) (b : ℕ) (w : List Bool) : ℤ := runningSum a b 0 w

def cat {a : ℤ} {b t u : ℕ} (p : Word a b t) (q : Word a b u) : Word a b (t+u) :=
  ⟨p.1++q.1, by rw [List.length_append,p.2.1,q.2.1]; ring,
    by rw [ones_append,p.2.2,q.2.2]; push_cast; ring⟩

theorem net_balanced {a : ℤ} {b t : ℕ} (p : Word a b t) : net a b p.1=0 := by
  rw [net_formula,p.2.1,p.2.2]
  push_cast
  ring

theorem weight_cat {a : ℤ} {b t u : ℕ} (p : Word a b t) (q : Word a b u) :
    weight a b (cat p q).1 = weight a b p.1+weight a b q.1 := by
  simp only [weight,cat,run_append,net_balanced p,add_zero]

theorem take_word_concat_left {a : ℤ} {b t u : ℕ} (p : Word a b t) (q : Word a b u) :
    ((cat p q).1).take (t*b)=p.1 := by
  change (p.1++q.1).take (t*b)=p.1
  simpa only [p.2.1] using (take_split p.1 q.1)

theorem drop_word_concat_left {a : ℤ} {b t u : ℕ} (p : Word a b t) (q : Word a b u) :
    ((cat p q).1).drop (t*b)=q.1 := by
  change (p.1++q.1).drop (t*b)=q.1
  simpa only [p.2.1] using (drop_split p.1 q.1)

theorem cat_inj {a : ℤ} {b t u : ℕ} {p p' : Word a b t} {q q' : Word a b u}
    (h : cat p q=cat p' q') : p=p' ∧ q=q' := by
  have hf := congrArg (fun w : Word a b (t+u) => w.1.take (t*b)) h
  have hg := congrArg (fun w : Word a b (t+u) => w.1.drop (t*b)) h
  simp only [take_word_concat_left] at hf
  simp only [drop_word_concat_left] at hg
  exact ⟨Subtype.ext hf,Subtype.ext hg⟩

def flatSplit {a : ℤ} {b : ℕ} (w : Word a b 2) (h : mid a b w.1=0) :
    Payload a b × Payload a b := by
  have hlen := w.2.1
  have hcount := w.2.2
  have ht : b≤w.1.length := by omega
  have ho := ones_drop_split w.1 b
  unfold mid at h
  refine ⟨⟨w.1.take b, ?_, ?_⟩,⟨w.1.drop b, ?_, ?_⟩⟩
  · rw [List.length_take,min_eq_left ht,Nat.one_mul]
  · simp only [Nat.cast_one,one_mul]; omega
  · rw [List.length_drop,Nat.one_mul]
    omega
  · simp only [Nat.cast_one,one_mul]; omega

theorem cat_flatSplit {a : ℤ} {b : ℕ} (w : Word a b 2) (h : mid a b w.1=0) :
    cat (flatSplit w h).1 (flatSplit w h).2=w := by
  apply Subtype.ext
  exact List.take_append_drop _ _

theorem payload_cat_left_marks {a : ℤ} {b : ℕ} (p : Payload a b) (q : Word a b 2) :
    mid a b (cat p q).1 = 0 ∧ mid₂ a b (cat p q).1=mid a b q.1 := by
  have hp : p.1.length=b := by simpa using p.2.1
  have ho : onesZ p.1=a := by simpa using p.2.2
  have hi : p.1.length+b=2*b := by omega
  constructor
  · unfold mid
    change onesZ ((p.1++q.1).take b)-a=0
    have h := take_split p.1 q.1
    rw [hp] at h
    rw [h,ho,sub_self]
  · unfold mid₂ mid
    change onesZ ((p.1++q.1).take (2*b))-2*a=onesZ (q.1.take b)-a
    have h := prefix_shift p.1 q.1 b
    rw [hi] at h
    rw [h,ones_append,ho]
    ring

theorem payload_cat_right_marks {a : ℤ} {b : ℕ} (q : Word a b 2) (p : Payload a b) :
    mid a b (cat q p).1=mid a b q.1 ∧ mid₂ a b (cat q p).1=0 := by
  have hl := q.2.1
  have hc := q.2.2
  constructor
  · unfold mid
    change onesZ ((q.1++p.1).take b)-a=onesZ (q.1.take b)-a
    rw [prefix_first _ _ _ (by omega)]
  · unfold mid₂
    change onesZ ((q.1++p.1).take (2*b))-2*a=0
    have h := take_split q.1 p.1
    rw [hl] at h
    rw [h,hc]
    norm_num

def activePositive {a : ℤ} {b : ℕ} (x : Active a b) : Bool :=
  decide (0<mid a b x.1.1)

theorem active_same_sign {a : ℤ} {b : ℕ} (x y : Active a b)
    (h : activePositive x=activePositive y) :
    (0<mid a b x.1.1 ∧ 0<mid a b y.1.1) ∨
      (mid a b x.1.1<0 ∧ mid a b y.1.1<0) := by
  have hx := x.2
  have hy := y.2
  by_cases hx' : 0<mid a b x.1.1
  · have hy' : 0<mid a b y.1.1 := by
      simpa [activePositive,hx'] using h.symm
    exact .inl ⟨hx',hy'⟩
  · have hy' : ¬0<mid a b y.1.1 := by
      simpa [activePositive,hx'] using h.symm
    exact .inr ⟨by omega,by omega⟩

#print axioms cat_inj
#print axioms cat_flatSplit
abbrev CutGood (a : ℤ) (b : ℕ) (A B : List Bool) (t : ℕ) :=
    0<t ∧ t<b ∧ diff a b A B t=0 ∧ ∀ s<t, diff a b A B s≠0

theorem word_has_cut {a : ℤ} {b : ℕ} (x y : Active a b)
    (h : activePositive x=activePositive y) :
    ∃ t, CutGood a b x.1.1 y.1.1 t :=
  word_cross a b x.1.1 y.1.1 x.1.2.1 (by simpa using x.1.2.2) (active_same_sign x y h)

noncomputable def chosenCut {a : ℤ} {b : ℕ} (x y : Active a b)
    (h : activePositive x=activePositive y) : ℕ :=
  Classical.choose (word_has_cut x y h)

theorem chosenCut_good {a : ℤ} {b : ℕ} (x y : Active a b)
    (h : activePositive x=activePositive y) :
    CutGood a b x.1.1 y.1.1 (chosenCut x y h) :=
  Classical.choose_spec (word_has_cut x y h)

noncomputable def typedSwitch {a : ℤ} {b : ℕ} (x y : Active a b)
    (h : activePositive x=activePositive y) : Double a b × Payload a b := by
  let t := chosenCut x y h
  let p := switch x.1.1 y.1.1 (b+t) t
  have ht := chosenCut_good x y h
  have hc := switch_counts a b x.1.1 y.1.1 t x.1.2.1 y.1.2.1
    (by simpa using x.1.2.2) (by simpa using y.1.2.2) (le_of_lt ht.2.1) ht.2.2.1
  have hm := switch_long_markers a b x.1.1 y.1.1 t x.1.2.1 y.1.2.1 (le_of_lt ht.2.1) ht.2.2.1
  refine ⟨⟨⟨p.1,hc.1,by simpa using hc.2.2.1⟩,?_⟩,⟨p.2,by simpa using hc.2.1,by simpa using hc.2.2.2⟩⟩
  change mid a b p.1≠0 ∧ mid₂ a b p.1≠0
  change mid a b p.1=mid a b x.1.1 ∧ mid₂ a b p.1=mid a b y.1.1 at hm
  exact ⟨hm.1.trans_ne x.2,hm.2.trans_ne y.2⟩

theorem typedSwitch_words {a : ℤ} {b : ℕ} (x y : Active a b)
    (h : activePositive x=activePositive y) :
    let o := typedSwitch x y h
    (o.1.1.1,o.2.1) = switch x.1.1 y.1.1 (b+chosenCut x y h) (chosenCut x y h) := rfl

theorem typedSwitch_weight {a : ℤ} {b : ℕ} (x y : Active a b)
    (h : activePositive x=activePositive y) :
    let p := typedSwitch x y h
    weight a b p.1.1.1+weight a b p.2.1=weight a b x.1.1+weight a b y.1.1 := by
  let t := chosenCut x y h
  have ht := chosenCut_good x y h
  have hxa := x.1.2.1
  have hyb := y.1.2.1
  have hp : b+t≤x.1.1.length := by omega
  have hq : t≤y.1.1.length := by omega
  have hdiff := ht.2.2.1
  change diff a b x.1.1 y.1.1 t=0 at hdiff
  unfold diff at hdiff
  have hones : onesZ (x.1.1.take (b+t)) = onesZ (y.1.1.take t)+a := by omega
  have hcut : net a b (x.1.1.take (b+t)) = net a b (y.1.1.take t) := by
    rw [net_formula,net_formula,List.length_take,List.length_take,min_eq_left hp,min_eq_left hq,hones]
    push_cast
    ring
  exact (switch_center a b x.1.1 y.1.1 (b+t) t hcut).symm

abbrev GoodPair (a : ℤ) (b : ℕ) :=
  {p : Active a b × Active a b // activePositive p.1=activePositive p.2}

noncomputable def liftPair {a : ℤ} {b : ℕ} (p : GoodPair a b) :
    Double a b × Payload a b := typedSwitch p.1.1 p.1.2 p.2

theorem earliest_unique (f : ℕ → ℤ) {t s : ℕ}
    (ht : f t=0∧∀ v<t,f v≠0) (hs : f s=0∧∀ v<s,f v≠0) : t=s := by
  rcases lt_trichotomy t s with h|h|h
  · exact (hs.2 t h ht.1).elim
  · exact h
  · exact (ht.2 s h hs.1).elim

theorem liftPair_injective {a : ℤ} {b : ℕ} :
    Function.Injective (@liftPair a b) := by
  intro p q hpq
  let x1 := p.1.1
  let x2 := p.1.2
  let y1 := q.1.1
  let y2 := q.1.2
  let t := chosenCut x1 x2 p.2
  let s := chosenCut y1 y2 q.2
  let Px := switch x1.1.1 x2.1.1 (b+t) t
  let Py := switch y1.1.1 y2.1.1 (b+s) s
  have hP : Px=Py := congrArg (fun out : Double a b × Payload a b => (out.1.1.1,out.2.1)) hpq
  have htx := chosenCut_good x1 x2 p.2
  have hty := chosenCut_good y1 y2 q.2
  have htlt : t<b := htx.2.1
  have hslt : s<b := hty.2.1
  have hxn := x1.1.2.1
  have hxm := x2.1.2.1
  have hyn := y1.1.2.1
  have hym := y2.1.2.1
  have hxt : b+t≤x1.1.1.length := by omega
  have hxu : t≤x2.1.1.length := by omega
  have hyt : b+s≤y1.1.1.length := by omega
  have hyu : s≤y2.1.1.length := by omega
  have h1 : diff a b Px.1 Px.2 t=0 ∧ ∀ r<t,diff a b Px.1 Px.2 r≠0 :=
    switch_recover_first a b _ _ _ hxt hxu htx.2.2
  have h2 : diff a b Py.1 Py.2 s=0 ∧ ∀ r<s,diff a b Py.1 Py.2 r≠0 :=
    switch_recover_first a b _ _ _ hyt hyu hty.2.2
  rw [←hP] at h2
  have hts : t=s := earliest_unique _ h1 h2
  have hC := congrArg (fun z : List Bool × List Bool => switch z.1 z.2 (b+t) t) hP
  change switch Px.1 Px.2 (b+t) t = switch Py.1 Py.2 (b+t) t at hC
  rw [switch_involutive _ _ _ _ hxt hxu] at hC
  rw [hts,switch_involutive _ _ _ _ hyt hyu] at hC
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst hC)))
    (Subtype.ext (Subtype.ext (congrArg Prod.snd hC)))

noncomputable def typedGeneral {a : ℤ} {b : ℕ} (x y : Active a b) :
    Double a b × Payload a b :=
  if h : activePositive x=activePositive y then typedSwitch x y h else typedSwitch x x rfl

noncomputable def typedUnsplit {a : ℤ} {b : ℕ} (l : Double a b) (f : Payload a b) :
    Option (Active a b × Active a b) := by
  classical
  exact if h : ∃ p : GoodPair a b, liftPair p=(l,f)
    then some (Classical.choose h).1 else none

theorem typed_unsplice {a : ℤ} {b : ℕ} (x y : Active a b)
    (h : activePositive x=activePositive y) :
    typedUnsplit (typedGeneral x y).1 (typedGeneral x y).2=some (x,y) := by
  classical
  let p : GoodPair a b := ⟨(x,y),h⟩
  have hG : typedGeneral x y=liftPair p := by simp [typedGeneral,h,liftPair,p]
  rw [hG]
  unfold typedUnsplit
  let he : ∃ q : GoodPair a b, liftPair q=((liftPair p).1,(liftPair p).2) := ⟨p,by cases liftPair p; rfl⟩
  rw [dif_pos he]
  have hh := Classical.choose_spec he
  have heq : Classical.choose he=p := liftPair_injective (by simpa only [Prod.mk.eta] using hh)
  rw [heq]

#print axioms liftPair_injective
#print axioms typed_unsplice
end QWordSwitch





namespace QSwitchCase

inductive R (X U : Type)
  | flat (u v : U)
  | active (x : X)

inductive L (X U Y : Type)
  | flat (u v w : U)
  | left (u : U) (x : X)
  | right (x : X) (u : U)
  | double (y : Y)

variable {X U Y : Type}

def encode (sgn : X → Bool) (splice : X → X → Y × U) :
    R X U × R X U × R X U → L X U Y × L X U Y
  | (.flat a b, .flat c d, .flat e f) => (.flat a b c,.flat d e f)
  | (.active x,.flat a b,.flat c d) => (.left a x,.flat b c d)
  | (.flat a b,.active x,.flat c d) => (.right x a,.flat b c d)
  | (.flat a b,.flat c d,.active x) => (.flat b c d,.left a x)
  | (.flat a b,.active x,.active y) => (.left a x,.left b y)
  | (.active x,.flat a b,.active y) => (.left a x,.right y b)
  | (.active x,.active y,.flat a b) => (.right x a,.left b y)
  | (.active x,.active y,.active z) =>
    if sgn x = sgn y then
      let q := splice x y
      (.double q.1,.left q.2 z)
    else if sgn x = sgn z then
      let q := splice x z
      (.double q.1,.right y q.2)
    else
      let q := splice y z
      (.left q.2 x,.double q.1)

def decode (unsplice : Y → U → Option (X × X)) :
    L X U Y × L X U Y → Option (R X U × R X U × R X U)
  | (.flat a b c,.flat d e f) => some (.flat a b,.flat c d,.flat e f)
  | (.left a x,.flat b c d) => some (.active x,.flat a b,.flat c d)
  | (.right x a,.flat b c d) => some (.flat a b,.active x,.flat c d)
  | (.flat b c d,.left a x) => some (.flat a b,.flat c d,.active x)
  | (.left a x,.left b y) => some (.flat a b,.active x,.active y)
  | (.left a x,.right y b) => some (.active x,.flat a b,.active y)
  | (.right x a,.left b y) => some (.active x,.active y,.flat a b)
  | (.double w,.left f z) => (unsplice w f).map fun q => (.active q.1,.active q.2,.active z)
  | (.double w,.right y f) => (unsplice w f).map fun q => (.active q.1,.active y,.active q.2)
  | (.left f x,.double w) => (unsplice w f).map fun q => (.active x,.active q.1,.active q.2)
  | _ => none

theorem encode_decode (sgn : X → Bool) (splice : X → X → Y×U)
    (unsplice : Y → U → Option (X×X))
    (hinv : ∀ a b, sgn a=sgn b → unsplice (splice a b).1 (splice a b).2=some (a,b))
    (r : R X U × R X U × R X U) :
    decode unsplice (encode sgn splice r)=some r := by
  obtain ⟨a,b,c⟩ := r
  cases a <;> cases b <;> cases c <;> try rfl
  rename_i x y z
  by_cases hxy : sgn x=sgn y
  · simp only [encode, if_pos hxy, decode, hinv x y hxy, Option.map_some]
  · by_cases hxz : sgn x=sgn z
    · simp only [encode, if_neg hxy, if_pos hxz, decode, hinv x z hxz, Option.map_some]
    · have hyz : sgn y=sgn z := by
        cases hx : sgn x <;> cases hy : sgn y <;> cases hz : sgn z <;>
          simp_all
      simp only [encode, if_neg hxy, if_neg hxz, decode, hinv y z hyz, Option.map_some]

theorem encode_injective (sgn : X → Bool) (splice : X → X → Y×U)
    (unsplice : Y → U → Option (X×X))
    (hinv : ∀ a b, sgn a=sgn b → unsplice (splice a b).1 (splice a b).2=some (a,b)) :
    Function.Injective (encode sgn splice) := by
  intro a b h
  have hh := congrArg (decode unsplice) h
  rwa [encode_decode sgn splice unsplice hinv, encode_decode sgn splice unsplice hinv,
    Option.some.injEq] at hh

def rweight (xw : X → ℤ) (uw : U → ℤ) : R X U → ℤ
  | .flat a b => uw a+uw b
  | .active x => xw x

def lweight (xw : X → ℤ) (uw : U → ℤ) (yw : Y → ℤ) : L X U Y → ℤ
  | .flat a b c => uw a+uw b+uw c
  | .left a x => uw a+xw x
  | .right x a => xw x+uw a
  | .double y => yw y

theorem encode_weight (sgn : X → Bool) (splice : X → X → Y×U)
    (xw : X → ℤ) (uw : U → ℤ) (yw : Y → ℤ)
    (hwt : ∀ a b, sgn a=sgn b → yw (splice a b).1 + uw (splice a b).2=xw a+xw b)
    (r : R X U × R X U × R X U) :
    let o := encode sgn splice r
    lweight xw uw yw o.1+lweight xw uw yw o.2 =
      rweight xw uw r.1+rweight xw uw r.2.1+rweight xw uw r.2.2 := by
  obtain ⟨a,b,c⟩ := r
  cases a <;> cases b <;> cases c <;>
      try (simp only [encode,lweight,rweight]; ring)
  rename_i x y z
  by_cases hxy : sgn x=sgn y
  · simp only [encode,if_pos hxy,lweight,rweight]
    have hw := hwt x y hxy
    linear_combination hw
  · by_cases hxz : sgn x=sgn z
    · simp only [encode,if_neg hxy,if_pos hxz,lweight,rweight]
      have hw := hwt x z hxz
      linear_combination hw
    · have hyz : sgn y=sgn z := by
        cases hx : sgn x <;> cases hy : sgn y <;> cases hz : sgn z <;>
          simp_all
      simp only [encode,if_neg hxy,if_neg hxz,lweight,rweight]
      have hw := hwt y z hyz
      linear_combination hw

#print axioms encode_injective
#print axioms encode_weight
end QSwitchCase

namespace QWordSwitch
abbrev R2 (a : ℤ) (b : ℕ) := QSwitchCase.R (Active a b) (Payload a b)
abbrev L3 (a : ℤ) (b : ℕ) := QSwitchCase.L (Active a b) (Payload a b) (Double a b)

def realizeR {a : ℤ} {b : ℕ} : R2 a b → Word a b 2
  | .flat u v => cat u v
  | .active x => x.1

def classifyR {a : ℤ} {b : ℕ} (w : Word a b 2) : R2 a b :=
  if h : mid a b w.1=0 then .flat (flatSplit w h).1 (flatSplit w h).2 else .active ⟨w,h⟩

theorem realize_classifyR {a : ℤ} {b : ℕ} (w : Word a b 2) :
    realizeR (classifyR w)=w := by
  by_cases h : mid a b w.1=0
  · simpa only [classifyR,dif_pos h,realizeR] using cat_flatSplit w h
  · simp only [classifyR,dif_neg h,realizeR]

theorem classifyR_inj {a : ℤ} {b : ℕ} : Function.Injective (@classifyR a b) := by
  intro p q h
  have h' := congrArg realizeR h
  simpa only [realize_classifyR] using h'

def realizeL {a : ℤ} {b : ℕ} : L3 a b → Word a b 3
  | .flat u v f => cat u (cat v f)
  | .left u x => cat u x.1
  | .right x u => cat x.1 u
  | .double y => y.1

def bitSignature {a : ℤ} {b : ℕ} (w : Word a b 3) : Bool×Bool :=
    (decide (mid a b w.1≠0),decide (mid₂ a b w.1≠0))

def tagSignature {a : ℤ} {b : ℕ} : L3 a b → Bool×Bool
  | .flat .. => (false,false)
  | .left .. => (false,true)
  | .right .. => (true,false)
  | .double .. => (true,true)

theorem payload_pair_marker {a : ℤ} {b : ℕ} (p q : Payload a b) :
    mid a b (cat p q).1=0 := by
  unfold mid
  have hk := take_word_concat_left p q
  simp only [Nat.one_mul] at hk
  rw [hk,p.2.2]
  norm_num

theorem realize_signature {a : ℤ} {b : ℕ} (l : L3 a b) :
    bitSignature (realizeL l)=tagSignature l := by
  cases l with
  | flat u v f =>
    have hh := payload_cat_left_marks u (cat v f)
    simp [realizeL,bitSignature,tagSignature,hh.1,hh.2,payload_pair_marker]
  | left u x =>
    have hh := payload_cat_left_marks u x.1
    simp [realizeL,bitSignature,tagSignature,hh.1,hh.2,x.2]
  | right x u =>
    have hh := payload_cat_right_marks x.1 u
    simp [realizeL,bitSignature,tagSignature,hh.1,hh.2,x.2]
  | double y => simp [realizeL,bitSignature,tagSignature,y.2.1,y.2.2]

theorem realizeL_inj {a : ℤ} {b : ℕ} : Function.Injective (@realizeL a b) := by
  intro l r h
  have hs := congrArg bitSignature h
  rw [realize_signature,realize_signature] at hs
  cases l <;> cases r <;> simp [tagSignature] at hs
  case flat.flat u v f u' v' f' =>
    obtain ⟨hu,hvf⟩ := cat_inj h
    obtain ⟨hv,hf⟩ := cat_inj hvf
    rw [hu,hv,hf]
  case left.left u x u' x' =>
    obtain ⟨hu,hx⟩ := cat_inj h
    rw [hu,Subtype.ext hx]
  case right.right x u x' u' =>
    obtain ⟨hx,hu⟩ := cat_inj h
    rw [hu,Subtype.ext hx]
  case double.double y y' => rw [Subtype.ext h]

theorem classifyR_weight {a : ℤ} {b : ℕ} (w : Word a b 2) :
    QSwitchCase.rweight (fun x : Active a b => weight a b x.1.1)
      (fun u : Payload a b => weight a b u.1) (classifyR w) = weight a b w.1 := by
  have h (r : R2 a b) :
    QSwitchCase.rweight (fun x : Active a b => weight a b x.1.1)
      (fun u : Payload a b => weight a b u.1) r = weight a b (realizeR r).1 := by
    cases r <;> simp [QSwitchCase.rweight,realizeR,weight_cat]
  rw [h,realize_classifyR]

theorem realizeL_weight {a : ℤ} {b : ℕ} (l : L3 a b) :
    weight a b (realizeL l).1 =
      QSwitchCase.lweight (fun x : Active a b => weight a b x.1.1)
        (fun u : Payload a b => weight a b u.1) (fun y : Double a b => weight a b y.1.1) l := by
  cases l <;> simp [QSwitchCase.lweight,realizeL,weight_cat,add_assoc]

def classifyWords {a : ℤ} {b : ℕ} (w : Word a b 2 × Word a b 2 × Word a b 2) :=
  (classifyR w.1,classifyR w.2.1,classifyR w.2.2)

noncomputable def encodeWords {a : ℤ} {b : ℕ} (w : Word a b 2 × Word a b 2 × Word a b 2) :
    Word a b 3 × Word a b 3 :=
  let ans := QSwitchCase.encode activePositive typedGeneral (classifyWords w)
  (realizeL ans.1,realizeL ans.2)

theorem encodeWords_inj {a : ℤ} {b : ℕ} : Function.Injective (@encodeWords a b) := by
  intro p q h
  unfold encodeWords at h
  have hh := Prod.ext (realizeL_inj (congrArg Prod.fst h)) (realizeL_inj (congrArg Prod.snd h))
  have hc := QSwitchCase.encode_injective activePositive typedGeneral typedUnsplit
    typed_unsplice hh
  exact Prod.ext (classifyR_inj (congrArg Prod.fst hc))
    (Prod.ext (classifyR_inj (congrArg (fun w => w.2.1) hc))
      (classifyR_inj (congrArg (fun w => w.2.2) hc)))

theorem encodeWords_weight {a : ℤ} {b : ℕ} (w : Word a b 2 × Word a b 2 × Word a b 2) :
    let o := encodeWords w
    weight a b o.1.1+weight a b o.2.1 =
      weight a b w.1.1+weight a b w.2.1.1+weight a b w.2.2.1 := by
  have hw : ∀ x y : Active a b, activePositive x=activePositive y →
      weight a b (typedGeneral x y).1.1.1+weight a b (typedGeneral x y).2.1 =
        weight a b x.1.1+weight a b y.1.1 := by
    intro x y h
    simpa only [typedGeneral,dif_pos h] using typedSwitch_weight x y h
  have he := QSwitchCase.encode_weight activePositive typedGeneral
    (fun x : Active a b => weight a b x.1.1) (fun u : Payload a b => weight a b u.1)
    (fun d : Double a b => weight a b d.1.1) hw (classifyWords w)
  simpa only [encodeWords,realizeL_weight,classifyWords,classifyR_weight] using he

theorem encodeWords_inversion_delta {a : ℤ} {b : ℕ} (hb : 0<b)
    (w : Word a b 2 × Word a b 2 × Word a b 2) :
    let o := encodeWords w
    inversions o.1.1+inversions o.2.1 =
      inversions w.1.1+inversions w.2.1.1+inversions w.2.2.1+3*a*((b : ℤ)-a) := by
  let x := w.1
  let y := w.2.1
  let z := w.2.2
  let l := (encodeWords w).1
  let r := (encodeWords w).2
  change inversions l.1+inversions r.1 =
    inversions x.1+inversions y.1+inversions z.1+3*a*((b : ℤ)-a)
  have h : weight a b l.1+weight a b r.1 =
      weight a b x.1+weight a b y.1+weight a b z.1 := encodeWords_weight w
  have bal {t : ℕ} (p : Word a b t) : (b : ℤ)*onesZ p.1=a*p.1.length := by
    rw [p.2.2,p.2.1]
    push_cast
    ring
  have hp := congrArg (fun c : ℤ => 2*c) h
  simp only [weight,mul_add] at hp
  rw [balanced_area a b l.1 (bal l),balanced_area a b r.1 (bal r),
      balanced_area a b x.1 (bal x),balanced_area a b y.1 (bal y),
      balanced_area a b z.1 (bal z)] at hp
  rw [l.2.1,r.2.1,x.2.1,y.2.1,z.2.1,l.2.2,r.2.2,x.2.2,y.2.2,z.2.2] at hp
  push_cast at hp
  have hk : (b : ℤ)*(2*(inversions l.1+inversions r.1)-
      2*(inversions x.1+inversions y.1+inversions z.1+3*a*((b : ℤ)-a)))=0 := by
    linear_combination hp
  have hb₀ : (b : ℤ)≠0 := by omega
  have hv := (mul_eq_zero.mp hk).resolve_left hb₀
  omega

#print axioms encodeWords_inj
#print axioms encodeWords_inversion_delta

end QWordSwitch
namespace QWordSwitch
open Polynomial
def binaryWords : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => [List.replicate (n+1) false]
  | n+1, k+1 =>
    (binaryWords n k).map (fun w => w++[true]) ++
      (binaryWords n (k+1)).map (fun w => w++[false])

noncomputable def countedGB : ℕ → ℕ → Polynomial ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => countedGB n k+X^(k+1)*countedGB n (k+1)

noncomputable def wordPoly (W : List (List Bool)) : Polynomial ℕ :=
  (W.map fun w => X^(inversions w).toNat).sum

theorem ones_nonneg (w : List Bool) : 0≤onesZ w := by
  induction w with
  | nil => simp [onesZ]
  | cons x w ih => cases x <;> simp [onesZ] <;> omega

theorem ones_le_length (w : List Bool) : onesZ w≤w.length := by
  induction w with
  | nil => simp [onesZ]
  | cons x w ih => cases x <;> simp [onesZ] <;> omega

theorem inversions_nonneg (w : List Bool) : 0≤inversions w := by
  induction w with
  | nil => simp [inversions]
  | cons x w ih =>
    have h := ones_le_length w
    cases x <;> simp [inversions] <;> omega

theorem inversions_append (p q : List Bool) :
    inversions (p++q)=inversions p+inversions q+onesZ p*((q.length:ℤ)-onesZ q) := by
  induction p with
  | nil => simp [inversions,onesZ]
  | cons x p ih =>
    cases x <;> simp [inversions,onesZ,ih,ones_append] <;> ring

theorem inv_append_true (w : List Bool) : inversions (w++[true])=inversions w := by
  simp [inversions_append,inversions,onesZ]

theorem inv_append_false (w : List Bool) :
    inversions (w++[false])=inversions w+onesZ w := by
  simp [inversions_append,inversions,onesZ]

theorem ones_replicate_false (n : ℕ) : onesZ (List.replicate n false)=0 := by
  induction n with
  | zero => simp [onesZ]
  | succ n ih => simp [List.replicate_succ,onesZ,ih]

theorem inv_replicate_false (n : ℕ) : inversions (List.replicate n false)=0 := by
  induction n with
  | zero => simp [inversions]
  | succ n ih => simp [List.replicate_succ,inversions,ih]

theorem binary_sound (n k : ℕ) (w : List Bool) (hw : w∈binaryWords n k) :
    w.length=n ∧ onesZ w=k := by
  induction n generalizing k w with
  | zero =>
    cases k with
    | zero =>
      have he : w=[] := by simpa [binaryWords] using hw
      simp [he,onesZ]
    | succ k => simp [binaryWords] at hw
  | succ n ih =>
    cases k with
    | zero =>
      have he : w=List.replicate (n+1) false := by simpa [binaryWords] using hw
      simp [he,ones_replicate_false]
    | succ k =>
      simp only [binaryWords,List.mem_append,List.mem_map] at hw
      rcases hw with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
      · obtain ⟨hn,hk⟩ := ih k v hv
        simp [hn,hk,ones_append,onesZ]
      · obtain ⟨hn,hk⟩ := ih (k+1) v hv
        simp [hn,hk,ones_append,onesZ]

theorem wordPoly_append (P Q : List (List Bool)) : wordPoly (P++Q)=wordPoly P+wordPoly Q := by
  simp [wordPoly,List.sum_append]

theorem wordPoly_true (P : List (List Bool)) :
    wordPoly (P.map (fun w => w++[true])) = wordPoly P := by
  simp [wordPoly,List.map_map,Function.comp_def,inv_append_true]

theorem wordPoly_false (P : List (List Bool)) (k : ℕ) (h : ∀ w∈P, onesZ w=k) :
    wordPoly (P.map (fun w => w++[false])) = X^k * wordPoly P := by
  induction P with
  | nil => simp [wordPoly]
  | cons w P ih =>
    have hw := h w (by simp)
    have hP : ∀ v∈P,onesZ v=k := fun v hv => h v (by simp [hv])
    have hn := inversions_nonneg w
    have ha : (inversions (w++[false])).toNat=(inversions w).toNat+k := by
      rw [inv_append_false,hw]
      omega
    change X^(inversions (w++[false])).toNat +
      wordPoly (P.map (fun w => w++[false])) = X^k*(X^(inversions w).toNat+wordPoly P)
    rw [ha,ih hP,pow_add]
    ring

theorem countedGB_wordPoly (n k : ℕ) : countedGB n k=wordPoly (binaryWords n k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [countedGB,binaryWords,wordPoly,inversions]
  | succ n ih =>
    cases k with
    | zero =>
      simp [countedGB,binaryWords,wordPoly,inv_replicate_false]
    | succ k =>
      rw [countedGB,binaryWords,wordPoly_append,wordPoly_true,wordPoly_false _ (k+1),ih,ih]
      intro w hw
      exact (binary_sound n (k+1) w hw).2

theorem word_all_false (w : List Bool) (h : onesZ w=0) : w=List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hn := ones_nonneg w
    cases x with
    | false =>
      have hw : onesZ w=0 := by simpa [onesZ] using h
      simp only [List.length_cons,List.replicate_succ]
      congr 1
      exact ih hw
    | true => simp [onesZ] at h; omega

theorem binary_complete (w : List Bool) (k : ℕ) (hk : onesZ w=k) :
    w∈binaryWords w.length k := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    have he : k=0 := by simpa [onesZ] using hk.symm
    simp [he,binaryWords]
  | append_singleton w x ih =>
    simp only [List.length_append,List.length_singleton] at *
    cases x with
    | false =>
      have hkw : onesZ w=k := by simpa [ones_append,onesZ] using hk
      cases k with
      | zero =>
        have he := word_all_false (w++[false]) (by simpa using hk)
        simpa only [List.length_append,List.length_singleton,binaryWords,List.mem_singleton] using he
      | succ k =>
        simp only [binaryWords,List.mem_append,List.mem_map]
        exact .inr ⟨w,ih _ hkw,rfl⟩
    | true =>
      have hkw : onesZ w+1=k := by simpa [ones_append,onesZ] using hk
      cases k with
      | zero => have hh := ones_nonneg w; omega
      | succ k =>
        have he : onesZ w=k := by omega
        simp only [binaryWords,List.mem_append,List.mem_map]
        exact .inl ⟨w,ih _ he,rfl⟩

#print axioms countedGB_wordPoly
#print axioms binary_complete
end QWordSwitch

namespace QWordSwitch
open Polynomial
theorem cons_append_singleton_injective (x : Bool) :
    Function.Injective (fun w : List Bool => w++[x]) := by
  intro a b h
  exact List.append_cancel_right h

theorem binary_append_false_ne_true (a b : List Bool) : a++[true] ≠ b++[false] := by
  intro h
  have hh := congrArg List.reverse h
  simpa using hh

theorem binary_nodup (n k : ℕ) : (binaryWords n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [binaryWords]
  | succ n ih =>
    cases k with
    | zero => simp [binaryWords]
    | succ k =>
      rw [binaryWords,List.nodup_append']
      refine ⟨(ih k).map (cons_append_singleton_injective true),
        (ih (k+1)).map (cons_append_singleton_injective false),?_⟩
      intro w ha hb
      obtain ⟨a,_,ha'⟩ := List.mem_map.mp ha
      obtain ⟨b,_,hb'⟩ := List.mem_map.mp hb
      exact binary_append_false_ne_true a b (ha'.trans hb'.symm)

noncomputable def scorePoly {α : Type} (score : α→ℤ) (S : List α) : Polynomial ℕ :=
  (S.map fun w => X^(score w).toNat).sum

theorem scorePoly_coeff {α : Type} (score : α→ℤ) (S : List α) (n : ℕ) :
    (scorePoly score S).coeff n = (S.filter fun w => decide ((score w).toNat=n)).length := by
  induction S with
  | nil => simp [scorePoly]
  | cons w S ih =>
    change (X^(score w).toNat+scorePoly score S).coeff n = _
    rw [coeff_add,coeff_X_pow,ih]
    by_cases h : (score w).toNat=n
    · simp [h,eq_comm,Nat.succ_eq_add_one,Nat.add_comm]
    · have h' : ¬ n=(score w).toNat := fun e => h e.symm
      simp [h,h']

theorem scorePoly_append {α : Type} (score : α→ℤ) (U V : List α) :
    scorePoly score (U++V) = scorePoly score U+scorePoly score V := by
  simp [scorePoly,List.sum_append]

theorem scorePoly_product_fixed {α β : Type}
    (f : α→ℤ) (g : β→ℤ) (a : α) (B : List β)
    (hf : 0≤f a) (hg : ∀ b∈B, 0≤g b) :
    scorePoly (fun p : α×β => f p.1+g p.2) (B.map fun b => (a,b)) =
      X^(f a).toNat*scorePoly g B := by
  induction B with
  | nil => simp [scorePoly]
  | cons b B ih =>
    have hb := hg b (by simp)
    have hB : ∀ b∈B,0≤g b := fun b h => hg b (by simp [h])
    have he : (f a+g b).toNat=(f a).toNat+(g b).toNat := by omega
    change X^(f a+g b).toNat+scorePoly (fun p : α×β => f p.1+g p.2)
      (B.map fun w => (a,w)) = X^(f a).toNat*(X^(g b).toNat+scorePoly g B)
    rw [he,ih hB,pow_add,mul_add]

theorem scorePoly_product {α β : Type} (f : α→ℤ) (g : β→ℤ)
    (A : List α) (B : List β)
    (hf : ∀ a∈A, 0≤f a) (hg : ∀ b∈B,0≤g b) :
    scorePoly (fun p : α×β => f p.1+g p.2) (A.product B) =
      scorePoly f A * scorePoly g B := by
  induction A with
  | nil => simp [scorePoly,List.product]
  | cons a A ih =>
    have ha := hf a (by simp)
    have hA : ∀ a∈A,0≤f a := fun a h => hf a (by simp [h])
    change scorePoly (fun p : α×β => f p.1+g p.2)
      ((B.map fun b => (a,b))++A.product B) =
      (X^(f a).toNat+scorePoly f A)*scorePoly g B
    rw [scorePoly_append,scorePoly_product_fixed _ _ _ _ ha hg,ih hA,add_mul]

theorem pair_words_nodup (n k : ℕ) :
    ((binaryWords n k).product (binaryWords n k)).Nodup :=
  (binary_nodup n k).product (binary_nodup n k)

theorem triple_words_nodup (n k : ℕ) :
    ((binaryWords n k).product ((binaryWords n k).product (binaryWords n k))).Nodup :=
  (binary_nodup n k).product (pair_words_nodup n k)

def score₂ (p : List Bool × List Bool) : ℤ := inversions p.1+inversions p.2
def score₃ (p : List Bool × List Bool × List Bool) : ℤ := inversions p.1+inversions p.2.1+inversions p.2.2

theorem score₂_nonneg (p : List Bool × List Bool) : 0≤score₂ p :=
  add_nonneg (inversions_nonneg _) (inversions_nonneg _)

theorem score₃_nonneg (p : List Bool × List Bool × List Bool) : 0≤score₃ p :=
  add_nonneg (add_nonneg (inversions_nonneg _) (inversions_nonneg _)) (inversions_nonneg _)

theorem power_pair_words (n k : ℕ) :
    scorePoly score₂ ((binaryWords n k).product (binaryWords n k)) = countedGB n k^2 := by
  unfold score₂
  rw [scorePoly_product]
  change wordPoly (binaryWords n k)*wordPoly (binaryWords n k) = _
  rw [←countedGB_wordPoly,pow_two]
  all_goals exact fun w _ => inversions_nonneg w

theorem power_triple_words (n k : ℕ) :
    scorePoly score₃ ((binaryWords n k).product ((binaryWords n k).product (binaryWords n k))) =
      countedGB n k^3 := by
  have he : score₃ = (fun p : List Bool × List Bool × List Bool => inversions p.1+score₂ p.2) := by
    funext p
    simp [score₃,score₂,add_assoc]
  rw [he,scorePoly_product,power_pair_words]
  · change wordPoly (binaryWords n k)*countedGB n k^2 = _
    rw [←countedGB_wordPoly]
    ring
  · exact fun w _ => inversions_nonneg w
  · exact fun p _ => score₂_nonneg p

#print axioms binary_nodup
#print axioms power_triple_words

end QWordSwitch
namespace QWordSwitch
open Polynomial
def unpackBinary (a b t : ℕ) (u : List Bool)
    (h : u∈binaryWords (t*b) (t*a)) : Word (a:ℤ) b t :=
  ⟨u,(binary_sound _ _ u h).1,by simpa only [Nat.cast_mul] using (binary_sound _ _ u h).2⟩

theorem word_mem_binary {a b t : ℕ} (u : Word (a:ℤ) b t) :
    u.1∈binaryWords (t*b) (t*a) := by
  have hw := binary_complete u.1 (t*a) (by simpa only [Nat.cast_mul] using u.2.2)
  simpa only [u.2.1] using hw

theorem gaussian_j2k3 (a b i : ℕ) (hab : a≤b) (hb : 0<b)
    (hi : 3*a*(b-a)≤i) :
    (X^(3*a*(b-a))*countedGB (2*b) (2*a)^3).coeff i ≤
      (countedGB (3*b) (3*a)^2).coeff i := by
  classical
  let s := 3*a*(b-a)
  let U := binaryWords (2*b) (2*a)
  let V := binaryWords (3*b) (3*a)
  let D := (U.product (U.product U)).filter (fun w => decide ((score₃ w).toNat=i-s))
  let E := (V.product V).filter (fun w => decide ((score₂ w).toNat=i))
  let fromD (p : ↥D.toFinset) : Word (a:ℤ) b 2 × Word (a:ℤ) b 2 × Word (a:ℤ) b 2 := by
    have h := p.2
    simp only [D,List.mem_toFinset,List.mem_filter,List.mem_product,decide_eq_true_eq] at h
    have hA : p.1.1∈U ∧ p.1.2∈U.product U := List.mem_product.mp h.1
    have hB : p.1.2.1∈U ∧ p.1.2.2∈U := List.mem_product.mp hA.2
    exact ⟨unpackBinary a b 2 p.1.1 hA.1,unpackBinary a b 2 p.1.2.1 hB.1,
      unpackBinary a b 2 p.1.2.2 hB.2⟩
  have hfrom : Function.Injective fromD := by
    intro p q h
    have h1 := congrArg (fun x : Word (a:ℤ) b 2 × Word (a:ℤ) b 2 × Word (a:ℤ) b 2 => x.1.1) h
    have h2 := congrArg (fun x : Word (a:ℤ) b 2 × Word (a:ℤ) b 2 × Word (a:ℤ) b 2 => x.2.1.1) h
    have h3 := congrArg (fun x : Word (a:ℤ) b 2 × Word (a:ℤ) b 2 × Word (a:ℤ) b 2 => x.2.2.1) h
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  let toBare (p : Word (a:ℤ) b 3 × Word (a:ℤ) b 3) : List Bool × List Bool := (p.1.1,p.2.1)
  have hbare : Function.Injective toBare := by
    intro p q h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  let FF (p : ↥D.toFinset) : ↥E.toFinset := by
    let o := encodeWords (fromD p)
    refine ⟨toBare o,?_⟩
    have hp := p.2
    simp only [D,List.mem_toFinset,List.mem_filter,List.mem_product,decide_eq_true_eq] at hp
    simp only [E,List.mem_toFinset,List.mem_filter,List.mem_product,decide_eq_true_eq]
    refine ⟨List.mem_product.mpr ⟨word_mem_binary o.1,word_mem_binary o.2⟩,?_⟩
    have hb' : (3 : ℤ)*a*((b : ℤ)-a)=s := by
      dsimp [s]
      push_cast [Nat.cast_sub hab]
      ring
    have h := encodeWords_inversion_delta (a:=(a:ℤ)) (b:=b) hb (fromD p)
    change score₂ (toBare o)=score₃ p.1+3*(a:ℤ)*((b:ℤ)-a) at h
    rw [h,hb']
    have hn := score₃_nonneg p.1
    have hs : s≤i := hi
    omega
  have hF : Function.Injective FF := by
    intro p q h
    have h' : toBare (encodeWords (fromD p))=toBare (encodeWords (fromD q)) :=
      congrArg Subtype.val h
    exact hfrom (encodeWords_inj (hbare h'))
  have hcard := Fintype.card_le_of_injective FF hF
  have hDN : D.Nodup := (triple_words_nodup (2*b) (2*a)).filter _
  have hEN : E.Nodup := (pair_words_nodup (3*b) (3*a)).filter _
  have hlens : D.length≤E.length := by
    simpa only [Fintype.card_coe,List.toFinset_card_of_nodup hDN,List.toFinset_card_of_nodup hEN] using hcard
  have hs : s≤i := hi
  change (X^s*countedGB (2*b) (2*a)^3).coeff i ≤ (countedGB (3*b) (3*a)^2).coeff i
  rw [coeff_X_pow_mul',if_pos hs,←power_triple_words,←power_pair_words,
    scorePoly_coeff,scorePoly_coeff]
  exact hlens

#print axioms gaussian_j2k3

theorem target_j2k3 (a b i : ℕ) (ha : 1≤a) (hab : 2*a≤b)
    (hi : a*(b-a)*2*(3-2)*3/2 < i) :
    (X^(a*(b-a)*2*(3-2)*3/2)*countedGB (2*b) (2*a)^3).coeff i ≤
      (countedGB (3*b) (3*a)^2).coeff i := by
  have he : a*(b-a)*2*(3-2)*3/2=3*a*(b-a) := by
    have h : a*(b-a)*2*(3-2)*3=2*(3*a*(b-a)) := by ring
    rw [h]
    omega
  rw [he] at hi ⊢
  exact gaussian_j2k3 a b i (by omega) (by omega) (by omega)

#print axioms target_j2k3

end QWordSwitch
namespace QWordSwitch
open Polynomial

theorem gaussian_j2k3_all (a b i : ℕ) (hab : a≤b) (hb : 0<b) :
    (X^(3*a*(b-a))*countedGB (2*b) (2*a)^3).coeff i ≤
      (countedGB (3*b) (3*a)^2).coeff i := by
  by_cases hi : 3*a*(b-a)≤i
  · exact gaussian_j2k3 a b i hab hb hi
  · rw [coeff_X_pow_mul',if_neg hi]
    exact Nat.zero_le _

#print axioms gaussian_j2k3_all
end QWordSwitch