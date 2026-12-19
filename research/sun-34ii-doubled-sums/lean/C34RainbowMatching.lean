import C34FiniteLopsided
import C34PermutationCoupling
namespace MPBypass.Rainbow
open Finset
open MPBypass.Lopsided MPBypass.PermutationCoupling
variable {A G : Type*} [Fintype A] [LinearOrder A]
abbrev Cell (A : Type*) := A×A
abbrev Line (A : Type*) := Sum A A
abbrev Bad (c : Cell A → G) := {e : Cell A × Cell A //
  e.1.1 < e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ c e.1=c e.2}
noncomputable section
open scoped Classical

def onLine (l : Line A) (q : Cell A) := match l with
  | .inl i => q.1=i
  | .inr j => q.2=j

def touches {c : Cell A→G} (e : Bad c) (l : Line A) :=
  onLine l e.1.1 ∨ onLine l e.1.2

def lines {c : Cell A→G} (e : Bad c) : Finset (Line A) :=
  {Sum.inl e.1.1.1, Sum.inl e.1.2.1, Sum.inr e.1.1.2, Sum.inr e.1.2.2}

def incident (c : Cell A→G) (l : Line A) : Finset (Bad c) :=
  univ.filter fun e=>touches e l

def N {c : Cell A→G} (e : Bad c) := (lines e).biUnion (incident c)

def load (c : Cell A→G) (l : Line A) :=
  (univ.filter (fun q : Cell A => ∃ z, onLine l z ∧ c z=c q)).card

def near {c : Cell A→G} (e : Bad c) (l : Line A) :=
  if onLine l e.1.1 then e.1.1 else e.1.2
def far {c : Cell A→G} (e : Bad c) (l : Line A) :=
  if onLine l e.1.1 then e.1.2 else e.1.1

omit [Fintype A] in
theorem near_on {c : Cell A→G} {e : Bad c} {l : Line A} (h : touches e l) :
    onLine l (near e l) := by
  unfold near
  split <;> rename_i h1
  · exact h1
  · exact h.resolve_left h1

omit [Fintype A] in
theorem near_color {c : Cell A→G} (e : Bad c) (l : Line A) : c (near e l)=c (far e l) := by
  by_cases h : onLine l e.1.1 <;> simp [near,far,h,e.2.2.2]

omit [Fintype A] in
theorem recover {c : Cell A→G} (e : Bad c) (l : Line A) :
    e.val = if (near e l).1 < (far e l).1 then (near e l,far e l) else (far e l,near e l) := by
  by_cases h : onLine l e.val.1 <;> simp [near,far,h,e.2.1,not_lt_of_gt e.2.1]

def proper (c : Cell A→G) := ∀ l z w, onLine l z → onLine l w → c z=c w → z=w

theorem card_incident {c : Cell A→G} (h : proper c) (l : Line A) :
    (incident c l).card ≤ load c l := by
  unfold load
  apply card_le_card_of_injOn (fun e => far e l)
  · intro e he
    have ht := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,near e l,near_on ht,near_color e l⟩
  · intro e he e' he' hfar
    change far e l=far e' l at hfar
    have hnear : near e l=near e' l :=
      h l _ _ (near_on (mem_filter.mp he).2) (near_on (mem_filter.mp he').2)
        ((near_color e l).trans ((congrArg c hfar).trans (near_color e' l).symm))
    apply Subtype.ext
    rw [recover e l,recover e' l,hnear,hfar]

theorem card_N {c : Cell A→G} {L : ℕ} (h : proper c) (bound : ∀ l, load c l≤L)
    (e : Bad c) : (N e).card ≤ 4*L := by
  have le4 : (lines e).card ≤ 4 := by
    unfold lines
    exact (card_insert_le ..).trans (by
      have h2 := card_insert_le (Sum.inl e.1.2.1 : Line A)
        ({Sum.inr e.1.1.2, Sum.inr e.1.2.2} : Finset (Line A))
      have h3 := card_insert_le (Sum.inr e.1.1.2 : Line A) ({Sum.inr e.1.2.2}:Finset (Line A))
      simp only [card_singleton] at h3; omega)
  calc
    _ ≤ ∑ l ∈ lines e, (incident c l).card := card_biUnion_le
    _ ≤ ∑ _l ∈ lines e, L := sum_le_sum fun l _ => (card_incident h l).trans (bound l)
    _ = (lines e).card*L := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ le4

def event {c : Cell A→G} (e : Bad c) : Finset (Equiv.Perm A) :=
  univ.filter (fun π => π e.1.1.1=e.1.1.2 ∧ π e.1.2.1=e.1.2.2)
def eSet {c : Cell A→G} (e : Bad c) : Set (A×A) := {e.1.1,e.1.2}
def family {c : Cell A→G} (s : Finset (Bad c)) : Set (Set (A×A)) :=
  {z | ∃ e ∈ s, z=eSet e}

theorem avoids_iff {c : Cell A→G} (s : Finset (Bad c)) (π : Equiv.Perm A) :
    π ∈ avoiding event s ↔ avoids (family s) π := by
  simp only [avoiding,mem_filter,mem_univ,true_and]
  constructor
  · intro hg t ht ep
    obtain ⟨e,he,rfl⟩ := ht
    apply hg e he
    apply mem_filter.mpr
    exact ⟨mem_univ _, ep e.1.1 (by simp [eSet]),ep e.1.2 (by simp [eSet])⟩
  · intro hg e he hit
    apply hg (eSet e) ⟨e,he,rfl⟩
    intro z hz
    have either : z=e.1.1 ∨ z=e.1.2 := by simpa [eSet] using hz
    obtain rfl|rfl := either
    · exact (mem_filter.mp hit).2.1
    · exact (mem_filter.mp hit).2.2

theorem separated {c : Cell A→G} {e : Bad c} {s : Finset (Bad c)} (hd : Disjoint s (N e))
    (q : Cell A) (hq : q∈ eSet e) : disjointFrom (family s) q.1 q.2 := by
  rintro t ⟨j,hj,rfl⟩ z hz
  have hh : j∉N e := fun he => disjoint_left.mp hd hj he
  have nottouch (l : Line A) (hl : l∈lines e) : ¬touches j l := fun hjt =>
    hh (mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨mem_univ _,hjt⟩⟩)
  have hQ : q=e.1.1 ∨ q=e.1.2 := by simpa [eSet] using hq
  have hZ : z=j.1.1 ∨ z=j.1.2 := by simpa [eSet] using hz
  have hr : Sum.inl q.1 ∈ lines e := by obtain rfl|rfl := hQ <;> simp [lines]
  have hc : Sum.inr q.2 ∈ lines e := by obtain rfl|rfl := hQ <;> simp [lines]
  constructor
  · intro eq
    apply nottouch (.inl q.1) hr
    obtain rfl|rfl := hZ
    · exact Or.inl eq
    · exact Or.inr eq
  · intro eq
    apply nottouch (.inr q.2) hc
    obtain rfl|rfl := hZ
    · exact Or.inl eq
    · exact Or.inr eq

theorem count_negative {c : Cell A→G} {s : Finset (Bad c)} {e : Bad c}
    (hd : Disjoint s (N e)) :
    (avoiding event s ∩ event e).card * (Fintype.card A*(Fintype.card A-1)) ≤
      (avoiding event s).card := by
  let F := family s
  have hc := disjoint_two_pair_count (F:=F) (a:=e.1.1.1) (b:=e.1.2.1) e.2.2.1
    (separated hd e.1.1 (by simp [eSet])) (separated hd e.1.2 (by simp [eSet]))
  have H0 : (avoiding event s).card=Fintype.card {π : Equiv.Perm A // avoids F π} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun π=>avoids_iff s π))
  have H1 : (avoiding event s ∩ event e).card =
      Fintype.card {π : Equiv.Perm A // avoids F π ∧ π e.1.1.1=e.1.1.2 ∧ π e.1.2.1=e.1.2.2} := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro π
    simp only [mem_inter,avoids_iff,event,mem_filter,mem_univ,true_and,F]
  rw [H0,H1]
  simpa only [Fintype.card_subtype_compl, Fintype.card_subtype_eq] using hc

/-- Fully instantiated finite local lemma. The only quantitative input is
a per-line bound on the number of cells using its colors. -/
theorem matching {c : Cell A→G} (h : proper c) {L : ℕ}
    (m3 : 3≤Fintype.card A) (bounds : ∀ l, load c l≤L)
    (small : 16*L≤Fintype.card A*(Fintype.card A-1)) :
    ∃ σ : Equiv.Perm A, Function.Injective (fun i=>c (i,σ i)) := by
  let B := Fintype.card A*(Fintype.card A-1)
  have hB : 2<B := by
    dsimp [B]
    calc
      _ < 3*2 := by decide
      _ ≤ _ := Nat.mul_le_mul m3 (by omega)
  have bpos : (0:ℚ)<B := by exact_mod_cast (by omega : 0<B)
  have hsmall : 2*(1/(B:ℚ))<1 := by
    rw [mul_one_div,div_lt_one bpos]
    exact_mod_cast hB
  obtain ⟨σ,hσ⟩ := finite_avoid event N (1/(B:ℚ)) (by positivity) hsmall
    (fun e s _ hD=> by
      rw [one_div_mul_eq_div,le_div_iff₀ bpos]
      exact_mod_cast count_negative hD)
    (fun e=>by
      have hn := card_N h bounds e
      have ht : 4*(N e).card≤B := by dsimp [B]; omega
      rw [mul_one_div,div_mul_eq_mul_div,div_le_one bpos]
      exact_mod_cast ht)
    (univ : Finset (Bad c))
  refine ⟨σ,?_⟩
  intro i j eq
  by_contra he
  obtain e|e := lt_or_gt_of_ne he
  · let bad : Bad c := ⟨((i,σ i),(j,σ j)),e,fun hij => he (σ.injective hij),eq⟩
    exact hσ bad (mem_univ _) (by simp [event,bad])
  · let bad : Bad c := ⟨((j,σ j),(i,σ i)),e,fun hij => he (σ.injective hij.symm),eq.symm⟩
    exact hσ bad (mem_univ _) (by simp [event,bad])

#print axioms card_N
#print axioms count_negative
#print axioms matching
end
end MPBypass.Rainbow
