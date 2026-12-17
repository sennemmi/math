import Potential400
/-!
Original contribution: a different blank-start configuration of the
same transition system reaches a previously proved renewal invariant.
The crucial theorem D400.recurrence is from hugolikesC/BB6-research,
commit 81a9433745c34448fa9b9a43345f40bcca8596b5, teams/D.
No assertion about a different initial state is taken on trust.
-/
namespace Fellow
open D400 D400.State D400.Out D400.Cfg

def fromB := R B blank blank
def checkpoint := c (sep 1 (d z))

-- The full blank-start prefix in the renamed table.  The half-tapes are
-- functions Nat → Bool, not a bounded search window.
set_option maxRecDepth 2048
private def q10 := L D (i (i (i (i blank)))) (i (i blank))
private theorem step10 : run 10 fromB = q10 := by rfl
private def q20 := L C (i blank) (o (i (o (i (i (i blank))))))
private theorem step20 : run 10 q10 = q20 := by rfl
private def q30 := L D (o (i (o (i blank)))) (i (i (o (i blank))))
private theorem step30 : run 10 q20 = q30 := by rfl
private def q40 := L D (o (i (i (i (i (i (o (i blank)))))))) (i (i (i blank)))
private theorem step40 : run 10 q30 = q40 := by rfl
private def q50 := L C (i (i (o (i blank)))) (o (i (o (i (o (i (o blank)))))))
private theorem step50 : run 10 q40 = q50 := by rfl
private def q60 := R B (i (o (i (i (i (i blank)))))) (i (o (i (o (i (o blank))))))
private theorem step60 : run 10 q50 = q60 := by rfl
private def q70 := L D (o (i (o (i (o (i (o (i (i (i (i blank))))))))))) (i (i (i blank)))
private theorem step70 : run 10 q60 = q70 := by rfl
private def q80 := L D (o (i (o (i (i (i (i blank))))))) (i (i (o (i (o (i (o blank)))))))
private theorem step80 : run 10 q70 = q80 := by rfl
private def q90 := L D (i (i (o (i (o (i (i (i (i (i (o (i (i (i (i blank))))))))))))))) (i blank)
private theorem step90 : run 10 q80 = q90 := by rfl
private def q100 := L C (o (i (i (i (i (i (o (i (i (i (i blank))))))))))) (o (i (o (i (o blank)))))
private theorem step100 : run 10 q90 = q100 := by rfl
private def q110 := L C (i (i (i (i (i (i (i blank))))))) (o (i (i (i (o (i (o (i (o blank)))))))))
private theorem step110 : run 10 q100 = q110 := by rfl
private def q120 := R B (i (o (i blank))) (i (o (i (o (i (o (i (i (i (o (i (o (i (o blank))))))))))))))
private theorem step120 : run 10 q110 = q120 := by rfl
private def q130 := L D (o (i (o (i (o (i (o (i blank)))))))) (i (i (o (i (o (i (o (i (o blank)))))))))
private theorem step130 : run 10 q120 = q130 := by rfl
private def q140 := R B (i (o (i (o (i (o (i (i (i (i (i (o (i (o (i (o (i blank))))))))))))))))) blank
private theorem step140 : run 10 q130 = q140 := by rfl
private def q150 := L C (i (i (o (i (o (i (i (i (i (i (o (i (o (i (o (i blank)))))))))))))))) (o (i (o blank)))
private theorem step150 : run 10 q140 = q150 := by rfl
private def q160 := R B (i (o (i (i (i (i (i (i (i (i (i (o (i (o (i (o (i blank))))))))))))))))) (i (o blank))
private theorem step160 : run 10 q150 = q160 := by rfl
private def q170 := L C (i (i (i (i (o (i (i (i (i (i (i (i (i (i (o (i (o (i (o (i blank)))))))))))))))))))) (o blank)
private theorem step170 : run 10 q160 = q170 := by rfl
private def q180 := L D (i (i (i (i (o (i (o (i (o (i blank)))))))))) (i (i (i (i (i (i (o (i (o (i (o blank)))))))))))
private theorem step180 : run 10 q170 = q180 := by rfl
private def q190 := L C (i (i (o (i (o (i blank)))))) (o (i (o (i (i (i (i (i (i (i (o (i (o (i (o blank)))))))))))))))
private theorem step190 : run 10 q180 = q190 := by rfl
private def q200 := R B (i (o (i (i (i (i (i blank))))))) (i (o (i (i (i (i (i (i (i (o (i (o (i (o blank))))))))))))))
private theorem step200 : run 10 q190 = q200 := by rfl
private def q210 := R B (i (i (i (i (i (o (i (i (i (i (i blank))))))))))) (i (i (i (i (i (o (i (o (i (o blank))))))))))
private theorem step210 : run 10 q200 = q210 := by rfl
private def q220 := R F (i (i (i (i (i (i (i blank))))))) (i (i (i (i (i (o (i (i (i (o (i (o (i (o blank))))))))))))))
private theorem step220 : run 10 q210 = q220 := by rfl
private def q230 := L C blank (o (i (o (i (o (i (o (i (o (i (i (i (o (i (i (i (o (i (o (i (o blank)))))))))))))))))))))
private theorem step230 : run 10 q220 = q230 := by rfl

theorem arrive : run 230 fromB = edge checkpoint := by
  rw [show 230 = 10 + 220 from rfl, cat, step10]
  rw [show 220 = 10 + 210 from rfl, cat, step20]
  rw [show 210 = 10 + 200 from rfl, cat, step30]
  rw [show 200 = 10 + 190 from rfl, cat, step40]
  rw [show 190 = 10 + 180 from rfl, cat, step50]
  rw [show 180 = 10 + 170 from rfl, cat, step60]
  rw [show 170 = 10 + 160 from rfl, cat, step70]
  rw [show 160 = 10 + 150 from rfl, cat, step80]
  rw [show 150 = 10 + 140 from rfl, cat, step90]
  rw [show 140 = 10 + 130 from rfl, cat, step100]
  rw [show 130 = 10 + 120 from rfl, cat, step110]
  rw [show 120 = 10 + 110 from rfl, cat, step120]
  rw [show 110 = 10 + 100 from rfl, cat, step130]
  rw [show 100 = 10 + 90 from rfl, cat, step140]
  rw [show 90 = 10 + 80 from rfl, cat, step150]
  rw [show 80 = 10 + 70 from rfl, cat, step160]
  rw [show 70 = 10 + 60 from rfl, cat, step170]
  rw [show 60 = 10 + 50 from rfl, cat, step180]
  rw [show 50 = 10 + 40 from rfl, cat, step190]
  rw [show 40 = 10 + 30 from rfl, cat, step200]
  rw [show 30 = 10 + 20 from rfl, cat, step210]
  rw [show 20 = 10 + 10 from rfl, cat, step220]
  rw [show 10 = 10 + 0 from rfl, cat, step230]
  simp only [run, q230, oblank]
  rfl

theorem inside : Inv checkpoint :=
  ⟨1, d z, 3, rfl, vLow vZ, by decide, by decide, fun he => False.elim (by omega)⟩

-- Extension depends only on the general invariant lemma, not on the
-- non-halting theorem for the A-start machine.
theorem extend {q} (hq : Inv q) (k : Nat) :
    ∃ n : Nat, k ≤ n ∧ ¬halted (run n (edge q)) := by
  induction k generalizing q with
  | zero =>
    exact ⟨0,Nat.zero_le _,by cases q <;> simp [run,edge,finish,halted]⟩
  | succ k ih =>
    obtain ⟨r,⟨j,hj,hr⟩,hi⟩ := recurrence hq
    obtain ⟨n,hn,hs⟩ := ih hi
    exact ⟨j+n,by omega,by rw [cat,hr]; exact hs⟩

theorem safeB (k : Nat) : ¬halted (run k fromB) := by
  obtain ⟨n,hn,hs⟩ := extend inside k
  apply safe_to (n:=230+n) (c:=fromB) ?_ k (by omega)
  rw [cat,arrive]
  exact hs

#print axioms arrive
#print axioms safeB
end Fellow

