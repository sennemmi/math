import CharZeroComplete
import ShiftedRational
import FinitePrefix
import CyclicBlockTransfer

/-! Target integration. Check the whole dependency chain before recording
any verification of the final theorem. The published Hall--Paige subsquare
theorem is an explicit argument, not a declaration of an axiom. -/

namespace SunDistinctPowers
open CharZeroModule ShiftedRational CyclicBlockTransfer MainAssembly
universe u

theorem asymptoticSun (hMP : MuyesserPokrovskiyThm14.{0}) :
    EventualSunDistinctPowers.{u} := by
  apply asymptotic_of_finite_part
  have hsmall (m : ℕ) (hm : 3≤m) := shifted_blocks_from_rational m (by
    intro M _ _ x hx
    apply char_zero_module_matching hm (rationalOffsets m) _ M x hx
    intro i j h
    apply Fin.ext
    have h' : (i.val:ℚ)+1=(j.val:ℚ)+1 := by
      simpa [rationalOffsets,integerOffsets] using h
    exact_mod_cast add_right_cancel h')
  obtain ⟨N,hN⟩ := block_matching_eventually hMP hsmall
  refine ⟨N,?_⟩
  intro n hn G _ horders m hmn x hx hfin
  apply solve_finite_prefix hmn horders x hx hfin
  intro d r k hd hp hk hend q hq
  exact hN n hn d r k hd hp hk hend q hq

#print axioms asymptoticSun
end SunDistinctPowers
