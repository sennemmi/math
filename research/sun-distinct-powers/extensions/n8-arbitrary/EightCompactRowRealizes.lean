import EightCompactArithmetic
import EightModularScore

namespace SunDistinctPowers.EightLocal.SeedChecker

/-- Recover the concrete step label from two distinct chosen rows.
The finite generator uses reduced fractions but keeps the same residue. -/
def rowLabel {m : ℕ} (d : ℕ) (i j : Fin m) : Label :=
  let a := i.val+1
  let b := j.val+1
  let g := Nat.gcd a b
  ⟨a/g,b/g,a*inverse d b % d⟩

theorem rowLabel_mem {m d : ℕ} {i j : Fin m} (h : i ≠ j) :
    rowLabel d i j ∈ labels m d := by
  have hin : i.val ≠ j.val := fun h' => h (Fin.ext h')
  simp only [labels,List.mem_eraseDups,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq]
  refine ⟨i.val,i.isLt,j.val,⟨j.isLt,hin.symm⟩,?_⟩
  unfold rowLabel
  have he : ((List.range m).map (fun b => inverse d (b+1)))[j.val]! = inverse d (j.val+1) := by
    rw [getElem!_pos]
    · simp
    · simp [j.isLt]
  rw [he]

/-- The exact rational ratio attached to the reduced label has not
changed. -/
theorem rowLabel_fraction {m : ℕ} (d : ℕ) (i j : Fin m) :
    ((rowLabel d i j).num : ℚ) / ((rowLabel d i j).den : ℚ) =
      ((i.val+1 : ℕ) : ℚ) / ((j.val+1 : ℕ) : ℚ) := by
  unfold rowLabel
  dsimp
  let u := i.val+1
  let v := j.val+1
  let g := u.gcd v
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have hu : g ∣ u := Nat.gcd_dvd_left _ _
  have hv : g ∣ v := Nat.gcd_dvd_right _ _
  have hV : 0 < v / g := by
    exact Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hv) hg
  have hx : g * (u/g) = u := Nat.mul_div_cancel' hu
  have hy : g * (v/g) = v := Nat.mul_div_cancel' hv
  have hq (a : ℕ) : (g : ℚ) * (a : ℚ) = (g*a : ℕ) := by simp
  change ((u/g : ℕ) : ℚ) / ((v/g : ℕ) : ℚ) = (u : ℚ)/(v : ℚ)
  apply (div_eq_div_iff (by exact_mod_cast hV.ne') (by exact_mod_cast (Nat.succ_pos j.val).ne')).2
  -- Cast the two unfactored weights before multiplying the fractions.
  have hx' : (u : ℚ) = (g : ℚ) * ((u/g : ℕ) : ℚ) := by exact_mod_cast hx.symm
  have hy' : (v : ℚ) = (g : ℚ) * ((v/g : ℕ) : ℚ) := by exact_mod_cast hy.symm
  calc
    ((u/g : ℕ) : ℚ) * (v : ℚ) =
      ((u/g : ℕ) : ℚ) * ((g : ℚ) * ((v/g : ℕ) : ℚ)) :=
        congrArg (fun x : ℚ => ((u/g : ℕ) : ℚ) * x) hy'
    _ = ((g : ℚ) * ((u/g : ℕ) : ℚ)) * ((v/g : ℕ) : ℚ) := by ac_rfl
    _ = (u : ℚ) * ((v/g : ℕ) : ℚ) :=
      congrArg (fun x : ℚ => x * ((v/g : ℕ) : ℚ)) hx'.symm

/-- Label transitions account for actual modular collisions, even
after multiplying every column by a common unit. -/
theorem rowLabel_res_realizes {m d : ℕ} (hd : 1 < d) (hmin : m < d.minFac)
    (y z : (ZMod d)ˣ) (i j : Fin m)
    (h : ((i.val+1 : ℕ) : ZMod d) * (y : ZMod d) =
      ((j.val+1 : ℕ) : ZMod d) * (z : ZMod d)) :
    mulMod d ((y : ZMod d).val) (rowLabel d i j).res = ((z : ZMod d).val) := by
  letI : NeZero d := ⟨by omega⟩
  let a := i.val+1
  let b := j.val+1
  have hc : Nat.Coprime b d := by
    exact (Nat.coprime_of_lt_minFac (by unfold b; omega) (by unfold b; have := j.isLt; omega)).symm
  let U := ZMod.unitOfCoprime b hc
  have hinv : (inverse d b : ZMod d) = ((U⁻¹ : (ZMod d)ˣ) : ZMod d) := cast_inverse hd hc
  have hres : ((rowLabel d i j).res : ZMod d) =
      (a : ZMod d) * ((U⁻¹ : (ZMod d)ˣ) : ZMod d) := by
    change ((a*inverse d b % d : ℕ) : ZMod d) = _
    rw [ZMod.natCast_mod,Nat.cast_mul,hinv]
  have hz : (y : ZMod d) * ((rowLabel d i j).res : ZMod d) = (z : ZMod d) := by
    rw [hres,← mul_assoc,mul_comm (y : ZMod d),h]
    rw [← ZMod.coe_unitOfCoprime b hc]
    calc
      (U : ZMod d) * (z : ZMod d) * ((U⁻¹ : (ZMod d)ˣ) : ZMod d) =
        (z : ZMod d) * ((U : ZMod d) * ((U⁻¹ : (ZMod d)ˣ) : ZMod d)) := by ac_rfl
      _ = _ := by rw [← Units.val_mul]; simp
  have hrr : (rowLabel d i j).res < d := Nat.mod_lt _ (by omega)
  simpa [mulMod,ZMod.val_mul,ZMod.val_natCast_of_lt hrr] using congrArg ZMod.val hz

#print axioms rowLabel_mem
#print axioms rowLabel_fraction
#print axioms rowLabel_res_realizes
end SunDistinctPowers.EightLocal.SeedChecker
