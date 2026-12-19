import Lean.Elab.Tactic.Omega

/-! The contracted odd-colour ladder of the different equal-residue
mod-4 branch. This module proves the right-heavy connectivity argument
from concrete rung and anchor edge hypotheses. It does not assert those
edges exist in the board (they are a separate incidence computation). -/
namespace DensePrime.EvenLadderConnectivity

universe u
variable {V : Type u} (Rel : V → V → Prop)

private theorem interval_forward (E : Nat → V) (base : V)
    (htrans : ∀ {x y z}, Rel x y → Rel y z → Rel x z)
    (l u : Nat) (hl : Rel base (E l))
    (step : ∀ i, l≤i → i<u → Rel (E i) (E (i+1))) :
    ∀ i, l≤i → i≤u → Rel base (E i) := by
  intro i
  induction i with
  | zero =>
    intro hi _
    have e : l=0 := by omega
    simpa only [e] using hl
  | succ i HI =>
    intro hi hu
    by_cases he : l=i+1
    · simpa only [he] using hl
    · exact htrans (HI (by omega) (by omega)) (step i (by omega) (by omega))

private theorem interval_backward (E : Nat → V) (base : V)
    (htrans : ∀ {x y z}, Rel x y → Rel y z → Rel x z)
    (l u : Nat) (hu : Rel base (E u))
    (step : ∀ i, l≤i → i<u → Rel (E (i+1)) (E i)) :
    ∀ i, l≤i → i≤u → Rel base (E i) := by
  have H : ∀ n, n≤u-l → Rel base (E (u-n)) := by
    intro n
    induction n with
    | zero => intro _; simpa only [Nat.sub_zero] using hu
    | succ n ih =>
      intro hn
      have e : u-(n+1)+1=u-n := by omega
      have H' := step (u-(n+1)) (by omega) (by omega)
      rw [e] at H'
      exact htrans (ih (by omega)) H'
  intro i hi hi'
  have e : u-(u-i)=i := by omega
  simpa only [e] using H (u-i) (by omega)

/-- For the right-heavy case `s>N`, every even and odd label lies in
one connected component. The exceptional rungs `k,N` and the missing
half-rung `s-1` are allowed exactly as in the board construction. -/
theorem right_heavy (E O : Nat → V) (hsymm : ∀ {x y}, Rel x y → Rel y x)
    (htrans : ∀ {x y z}, Rel x y → Rel y z → Rel x z)
    (hzero : Rel (E 0) (E 0)) {s N k : Nat} (hkn : 0<k) (hkN : k≤N) (hNs : N<s)
    (forward : ∀ i, i<s+N → i≠s-1 → Rel (O i) (E (i+1)))
    (rung : ∀ i, i<s+N → i≠k → i≠N → Rel (E i) (O i))
    (back_anchor : Rel (E N) (E 0)) (middle_anchor : Rel (E s) (O 0))
    (bridge : Rel (O N) (O (N-1)) ∨ (N+1<s ∧ Rel (E N) (O (N+1)))) :
    ∀ i, i<s+N → Rel (E 0) (E i) ∧ Rel (E 0) (O i) := by
  have step (i : Nat) (hi : i<s+N) (hik : i≠k) (hiN : i≠N) (his : i≠s-1) :
      Rel (E i) (E (i+1)) := htrans (rung i hi hik hiN) (forward i hi his)
  have low (i : Nat) (hi : i≤k) : Rel (E 0) (E i) :=
    interval_forward Rel E (E 0) htrans 0 k hzero (fun j _ hj => step j (by omega) (by omega)
      (by omega) (by omega)) i (by omega) hi
  have upper (i : Nat) (hi : k+1≤i) (hu : i≤N) : Rel (E 0) (E i) :=
    interval_backward Rel E (E 0) htrans (k+1) N (hsymm back_anchor) (fun j hj hJ =>
      hsymm (step j (by omega) (by omega) (by omega) (by omega))) i hi hu
  have low_even (i : Nat) (hi : i≤N) : Rel (E 0) (E i) := by
    by_cases hh : i≤k
    · exact low i hh
    · exact upper i (by omega) hi
  have low_odd (i : Nat) (hi : i<N) : Rel (E 0) (O i) := by
    by_cases hk : i=k
    · exact htrans (upper (i+1) (by omega) (by omega)) (hsymm (forward i (by omega) (by omega)))
    · exact htrans (low_even i (by omega)) (rung i (by omega) hk (by omega))
  have odd_bridge : Rel (E 0) (O N) := by
    rcases bridge with H|⟨Hns,H⟩
    · exact htrans (low_odd (N-1) (by omega)) (hsymm H)
    · exact htrans (htrans (htrans (hsymm back_anchor) H)
        (hsymm (rung (N+1) (by omega) (by omega) (by omega))))
        (hsymm (forward N (by omega) (by omega)))
  have mid (i : Nat) (hi : N<i) (hu : i<s) : Rel (E 0) (E i) := by
    have first : Rel (E 0) (E (N+1)) :=
      htrans odd_bridge (forward N (by omega) (by omega))
    apply interval_forward Rel E (E 0) htrans (N+1) (s-1) first (fun j hj hJ =>
      step j (by omega) (by omega) (by omega) (by omega)) i (by omega) (by omega)
  have high (i : Nat) (hi : s≤i) (hu : i<s+N) : Rel (E 0) (E i) := by
    have hs : Rel (E 0) (E s) := htrans (low_odd 0 (by omega)) (hsymm middle_anchor)
    apply interval_forward Rel E (E 0) htrans s (s+N-1) hs (fun j hj hJ =>
      step j (by omega) (by omega) (by omega) (by omega)) i hi (by omega)
  intro i hi
  have ev : Rel (E 0) (E i) := by
    by_cases hh : i≤N
    · exact low_even i hh
    · by_cases hh' : i<s
      · exact mid i (by omega) hh'
      · exact high i (by omega) hi
  refine ⟨ev,?_⟩
  by_cases hh : i<N
  · exact low_odd i hh
  · by_cases hh' : i=N
    · simpa only [hh'] using odd_bridge
    · exact htrans ev (rung i hi (by omega) hh')

/-- The complementary left-heavy contracted ladder. The extra two-step
edges before the missing rung and the bridge at 2s close every gap. -/
theorem left_heavy (E O : Nat → V) (hrefl : ∀ x, Rel x x)
    (hsymm : ∀ {x y}, Rel x y → Rel y x)
    (htrans : ∀ {x y z}, Rel x y → Rel y z → Rel x z)
    {s N k d : Nat} (hd : N=s+d) (hdk : d+2<k) (hks : k≤s) (hkN : k<N)
    (forward : ∀ i, i<s+N → i≠s-1 → Rel (O i) (E (i+1)))
    (rung : ∀ i, i<s+N → d<i → i≠k → i≠N → Rel (E i) (O i))
    (skip : ∀ i, i+2≤s → Rel (E i) (O (i+1)))
    (back_anchor : Rel (E N) (E 0)) (middle_anchor : Rel (E s) (O 0))
    (bridge : Rel (O N) (O (N-1))) (long_bridge : Rel (E s) (E (2*s))) :
    ∀ i, i<s+N → Rel (E 0) (E i) ∧ Rel (E 0) (O i) := by
  have step (i : Nat) (hi : i<s+N) (hid : d<i) (hik : i≠k) (hiN : i≠N)
      (his : i≠s-1) : Rel (E i) (E (i+1)) :=
    htrans (rung i hi hid hik hiN) (forward i hi his)
  have band_step (i : Nat) (hi : i≤d) : Rel (E i) (E (i+2)) :=
    htrans (skip i (by omega)) (forward (i+1) (by omega) (by omega))
  have band_end : Rel (E (d+1)) (E (d+2)) :=
    step (d+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have band (i : Nat) (hi : i≤d+2) : Rel (E i) (E (d+1)) := by
    have go (n : Nat) : ∀ j, j≤d+2 → d+2-j=n → Rel (E j) (E (d+1)) := by
      induction n using Nat.strongRecOn
      rename_i n ih
      intro j hj hnj
      by_cases H₁ : j=d+1
      · rw [H₁]
        exact hrefl _
      by_cases H₂ : j=d+2
      · rw [H₂]
        exact hsymm band_end
      have hj' : j≤d := by omega
      exact htrans (band_step j hj') (ih (d+2-(j+2)) (by omega) (j+2) (by omega) rfl)
    exact go _ i hi rfl
  have initial (i : Nat) (hi : i≤d+2) : Rel (E 0) (E i) :=
    htrans (band 0 (by omega)) (hsymm (band i hi))
  have left_even (i : Nat) (hi : i<s) : Rel (E 0) (E i) := by
    induction i with
    | zero => exact hrefl _
    | succ i IH =>
      by_cases HB : i+1≤d+2
      · exact initial _ HB
      have hh : Rel (E 0) (E i) := IH (by omega)
      by_cases k_i : i=k
      · have K := hsymm (rung (i+1) (by omega) (by omega) (by omega) (by omega))
        exact htrans (htrans hh (skip i (by omega))) K
      · exact htrans hh (step i (by omega) (by omega) k_i (by omega) (by omega))
  have left_odd (i : Nat) (hi : i<s) : Rel (E 0) (O i) := by
    by_cases hd' : i≤d
    · exact htrans (initial (i+1) (by omega)) (hsymm (forward i (by omega) (by omega)))
    by_cases hk : i=k
    · by_cases hs : i+1=s
      · have H := skip (i-1) (by omega)
        rw [show i-1+1=i by omega] at H
        exact htrans (left_even (i-1) (by omega)) H
      · exact htrans (left_even (i+1) (by omega)) (hsymm (forward i (by omega) (by omega)))
    exact htrans (left_even i hi) (rung i (by omega) (by omega) hk (by omega))
  have anchor_s : Rel (E 0) (E s) := htrans (left_odd 0 (by omega)) (hsymm middle_anchor)
  have anchor_N : Rel (E 0) (E N) := hsymm back_anchor
  have tail (i : Nat) (hi : N<i) (Hi : i<s+N) (initial_tail : Rel (E 0) (E (N+1))) :
      Rel (E 0) (E i) := by
    exact interval_forward Rel E (E 0) htrans (N+1) (s+N-1) initial_tail
      (fun j hj hJ => step j (by omega) (by omega) (by omega) (by omega) (by omega))
      i (by omega) (by omega)
  have htail : Rel (E 0) (O N) ∧ Rel (E 0) (E (N+1)) := by
    by_cases Hks : k=s
    · have h₂s := htrans anchor_s long_bridge
      have Ht : Rel (E 0) (E (N+1)) :=
        interval_backward Rel E (E 0) htrans (N+1) (2*s) h₂s
          (fun j hj hJ => hsymm (step j (by omega) (by omega) (by omega) (by omega) (by omega)))
          (N+1) (by omega) (by omega)
      exact ⟨htrans Ht (hsymm (forward N (by omega) (by omega))),Ht⟩
    · have hprev : Rel (E 0) (O (N-1)) := by
        by_cases hNs : N=s
        · exact left_odd (N-1) (by omega)
        · have H := forward (N-1) (by omega) (by omega)
          rw [show N-1+1=N by omega] at H
          exact htrans anchor_N (hsymm H)
      have H := htrans hprev (hsymm bridge)
      exact ⟨H,htrans H (forward N (by omega) (by omega))⟩
  have mid_non (i : Nat) (hi : s≤i) (hu : i<N) (hk' : k≠s) : Rel (E 0) (E i) :=
    interval_forward Rel E (E 0) htrans s (N-1) anchor_s
      (fun j hj hJ => step j (by omega) (by omega) (by omega) (by omega) (by omega))
      i hi (by omega)
  have mid_yes (i : Nat) (hi : s≤i) (hu : i<N) (hk' : k=s) : Rel (E 0) (O i) := by
    have H := htrans htail.1 bridge
    exact interval_backward Rel O (E 0) htrans s (N-1) H
      (fun j hj hJ => hsymm (htrans (forward j (by omega) (by omega))
        (rung (j+1) (by omega) (by omega) (by omega) (by omega)))) i hi (by omega)
  intro i Hi
  by_cases hi : i<s
  · exact ⟨left_even i hi,left_odd i hi⟩
  by_cases hu : i<N
  · by_cases hk' : k=s
    · have z := mid_yes i (by omega) hu hk'
      by_cases heq : i=s
      · exact ⟨by simpa only [heq] using anchor_s,z⟩
      · exact ⟨htrans z (hsymm (rung i Hi (by omega) (by omega) (by omega))),z⟩
    · have z := mid_non i (by omega) hu hk'
      exact ⟨z,htrans z (rung i Hi (by omega) (by omega) (by omega))⟩
  by_cases hn : i=N
  · simpa only [hn] using (show Rel (E 0) (E N) ∧ Rel (E 0) (O N) from ⟨anchor_N,htail.1⟩)
  have z := tail i (by omega) Hi htail.2
  exact ⟨z,htrans z (rung i Hi (by omega) (by omega) (by omega))⟩

/-- At the antipodal boundary A=0 and B=m there is no intermediate
missing rung: only rungs 0 and s are absent. The initial skip already
connects the whole lower ladder, even at s=2. -/
theorem zero_equal_blocks (E O : Nat → V) (hrefl : ∀ x, Rel x x)
    (hsymm : ∀ {x y}, Rel x y → Rel y x)
    (htrans : ∀ {x y z}, Rel x y → Rel y z → Rel x z)
    {s : Nat} (hs : 2≤s)
    (forward : ∀ i, i<2*s → i≠s-1 → Rel (O i) (E (i+1)))
    (rung : ∀ i, 0<i → i<2*s → i≠s → Rel (E i) (O i))
    (initial_skip : Rel (E 0) (O 1))
    (back_anchor : Rel (E s) (E 0)) (bridge : Rel (O s) (O (s-1))) :
    ∀ i, i<2*s → Rel (E 0) (E i) ∧ Rel (E 0) (O i) := by
  have init : Rel (E 0) (E 1) := htrans initial_skip (hsymm (rung 1 (by omega) (by omega) (by omega)))
  have step (j : Nat) (hj₀ : 0<j) (hj₁ : j<2*s) (hjs : j≠s) (hjs' : j≠s-1) :
      Rel (E j) (E (j+1)) := htrans (rung j hj₀ hj₁ hjs) (forward j hj₁ hjs')
  have lower (i : Nat) (hi₀ : 0<i) (hi₁ : i<s) : Rel (E 0) (E i) :=
    interval_forward Rel E (E 0) htrans 1 (s-1) init
      (fun j hj hJ => step j (by omega) (by omega) (by omega) (by omega)) i (by omega) (by omega)
  have low_odd (i : Nat) (hi : i<s) : Rel (E 0) (O i) := by
    by_cases h : i=0
    · subst i
      exact htrans init (hsymm (forward 0 (by omega) (by omega)))
    · exact htrans (lower i (by omega) hi) (rung i (by omega) (by omega) (by omega))
  have middle : Rel (E 0) (O s) := htrans (low_odd (s-1) (by omega)) (hsymm bridge)
  have upper (i : Nat) (hi₀ : s<i) (hi₁ : i<2*s) : Rel (E 0) (E i) :=
    interval_forward Rel E (E 0) htrans (s+1) (2*s-1) (htrans middle (forward s (by omega) (by omega)))
      (fun j hj hJ => step j (by omega) (by omega) (by omega) (by omega)) i (by omega) (by omega)
  intro i hi
  by_cases h₀ : i=0
  · subst i
    exact ⟨hrefl _,low_odd 0 (by omega)⟩
  by_cases h₁ : i<s
  · exact ⟨lower i (by omega) h₁,low_odd i h₁⟩
  by_cases h₂ : i=s
  · subst i
    exact ⟨hsymm back_anchor,middle⟩
  have he := upper i (by omega) hi
  exact ⟨he,htrans he (rung i (by omega) hi h₂)⟩

#print axioms right_heavy
#print axioms zero_equal_blocks
#print axioms left_heavy

end DensePrime.EvenLadderConnectivity
