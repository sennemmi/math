import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
namespace SunDistinctPowers.EightLocal

private theorem seven_order_witness :
    (7 : ZMod 11954825999) ^ 11954825998 = 1 ∧
    (7 : ZMod 11954825999) ^ 5977412999 ≠ 1 ∧
    (7 : ZMod 11954825999) ^ 211766 ≠ 1 ∧
    (7 : ZMod 11954825999) ^ 112906 ≠ 1 := by
  have h1 : (7 : ZMod 11954825999)^1 = (7 : ZMod 11954825999) := pow_one _
  have h2 : (7 : ZMod 11954825999)^2 = (49 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^2 = (7 : ZMod 11954825999)^(1+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h1] <;> first | rfl | (change ((7 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((49 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h3 : (7 : ZMod 11954825999)^3 = (343 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^3 = (7 : ZMod 11954825999)^(1+1+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h1] <;> first | rfl | (change ((7 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((343 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h5 : (7 : ZMod 11954825999)^5 = (16807 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^5 = (7 : ZMod 11954825999)^(2+2+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h2] <;> first | rfl | (change ((49 : ℕ) : ZMod 11954825999) * ((49 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((16807 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h6 : (7 : ZMod 11954825999)^6 = (117649 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^6 = (7 : ZMod 11954825999)^(3+3) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h3] <;> first | rfl | (change ((343 : ℕ) : ZMod 11954825999) * ((343 : ℕ) : ZMod 11954825999) = ((117649 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h11 : (7 : ZMod 11954825999)^11 = (1977326743 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^11 = (7 : ZMod 11954825999)^(5+5+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h5] <;> first | rfl | (change ((16807 : ℕ) : ZMod 11954825999) * ((16807 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((1977326743 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h12 : (7 : ZMod 11954825999)^12 = (1886461202 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^12 = (7 : ZMod 11954825999)^(6+6) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h6] <;> first | rfl | (change ((117649 : ℕ) : ZMod 11954825999) * ((117649 : ℕ) : ZMod 11954825999) = ((1886461202 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h13 : (7 : ZMod 11954825999)^13 = (1250402415 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^13 = (7 : ZMod 11954825999)^(6+6+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h6] <;> first | rfl | (change ((117649 : ℕ) : ZMod 11954825999) * ((117649 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((1250402415 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h22 : (7 : ZMod 11954825999)^22 = (11450089647 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^22 = (7 : ZMod 11954825999)^(11+11) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h11] <;> first | rfl | (change ((1977326743 : ℕ) : ZMod 11954825999) * ((1977326743 : ℕ) : ZMod 11954825999) = ((11450089647 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h25 : (7 : ZMod 11954825999)^25 = (6197821249 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^25 = (7 : ZMod 11954825999)^(12+12+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h12] <;> first | rfl | (change ((1886461202 : ℕ) : ZMod 11954825999) * ((1886461202 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((6197821249 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h27 : (7 : ZMod 11954825999)^27 = (4822591226 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^27 = (7 : ZMod 11954825999)^(13+13+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h13] <;> first | rfl | (change ((1250402415 : ℕ) : ZMod 11954825999) * ((1250402415 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((4822591226 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h44 : (7 : ZMod 11954825999)^44 = (8412458024 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^44 = (7 : ZMod 11954825999)^(22+22) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h22] <;> first | rfl | (change ((11450089647 : ℕ) : ZMod 11954825999) * ((11450089647 : ℕ) : ZMod 11954825999) = ((8412458024 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h51 : (7 : ZMod 11954825999)^51 = (7974822548 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^51 = (7 : ZMod 11954825999)^(25+25+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h25] <;> first | rfl | (change ((6197821249 : ℕ) : ZMod 11954825999) * ((6197821249 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((7974822548 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h55 : (7 : ZMod 11954825999)^55 = (7872513349 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^55 = (7 : ZMod 11954825999)^(27+27+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h27] <;> first | rfl | (change ((4822591226 : ℕ) : ZMod 11954825999) * ((4822591226 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((7872513349 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h89 : (7 : ZMod 11954825999)^89 = (3424689208 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^89 = (7 : ZMod 11954825999)^(44+44+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h44] <;> first | rfl | (change ((8412458024 : ℕ) : ZMod 11954825999) * ((8412458024 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((3424689208 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h103 : (7 : ZMod 11954825999)^103 = (7268637526 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^103 = (7 : ZMod 11954825999)^(51+51+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h51] <;> first | rfl | (change ((7974822548 : ℕ) : ZMod 11954825999) * ((7974822548 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((7268637526 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h110 : (7 : ZMod 11954825999)^110 = (3125029339 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^110 = (7 : ZMod 11954825999)^(55+55) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h55] <;> first | rfl | (change ((7872513349 : ℕ) : ZMod 11954825999) * ((7872513349 : ℕ) : ZMod 11954825999) = ((3125029339 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h178 : (7 : ZMod 11954825999)^178 = (2184249175 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^178 = (7 : ZMod 11954825999)^(89+89) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h89] <;> first | rfl | (change ((3424689208 : ℕ) : ZMod 11954825999) * ((3424689208 : ℕ) : ZMod 11954825999) = ((2184249175 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h206 : (7 : ZMod 11954825999)^206 = (4956311110 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^206 = (7 : ZMod 11954825999)^(103+103) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h103] <;> first | rfl | (change ((7268637526 : ℕ) : ZMod 11954825999) * ((7268637526 : ℕ) : ZMod 11954825999) = ((4956311110 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h220 : (7 : ZMod 11954825999)^220 = (2752413477 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^220 = (7 : ZMod 11954825999)^(110+110) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h110] <;> first | rfl | (change ((3125029339 : ℕ) : ZMod 11954825999) * ((3125029339 : ℕ) : ZMod 11954825999) = ((2752413477 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h356 : (7 : ZMod 11954825999)^356 = (6014091670 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^356 = (7 : ZMod 11954825999)^(178+178) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h178] <;> first | rfl | (change ((2184249175 : ℕ) : ZMod 11954825999) * ((2184249175 : ℕ) : ZMod 11954825999) = ((6014091670 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h413 : (7 : ZMod 11954825999)^413 = (3573723194 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^413 = (7 : ZMod 11954825999)^(206+206+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h206] <;> first | rfl | (change ((4956311110 : ℕ) : ZMod 11954825999) * ((4956311110 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((3573723194 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h441 : (7 : ZMod 11954825999)^441 = (7168330633 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^441 = (7 : ZMod 11954825999)^(220+220+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h220] <;> first | rfl | (change ((2752413477 : ℕ) : ZMod 11954825999) * ((2752413477 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((7168330633 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h712 : (7 : ZMod 11954825999)^712 = (3469382604 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^712 = (7 : ZMod 11954825999)^(356+356) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h356] <;> first | rfl | (change ((6014091670 : ℕ) : ZMod 11954825999) * ((6014091670 : ℕ) : ZMod 11954825999) = ((3469382604 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h827 : (7 : ZMod 11954825999)^827 = (1128805295 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^827 = (7 : ZMod 11954825999)^(413+413+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h413] <;> first | rfl | (change ((3573723194 : ℕ) : ZMod 11954825999) * ((3573723194 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((1128805295 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h882 : (7 : ZMod 11954825999)^882 = (1178323832 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^882 = (7 : ZMod 11954825999)^(441+441) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h441] <;> first | rfl | (change ((7168330633 : ℕ) : ZMod 11954825999) * ((7168330633 : ℕ) : ZMod 11954825999) = ((1178323832 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h1425 : (7 : ZMod 11954825999)^1425 = (9852020628 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^1425 = (7 : ZMod 11954825999)^(712+712+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h712] <;> first | rfl | (change ((3469382604 : ℕ) : ZMod 11954825999) * ((3469382604 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((9852020628 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h1654 : (7 : ZMod 11954825999)^1654 = (6777159712 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^1654 = (7 : ZMod 11954825999)^(827+827) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h827] <;> first | rfl | (change ((1128805295 : ℕ) : ZMod 11954825999) * ((1128805295 : ℕ) : ZMod 11954825999) = ((6777159712 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h1764 : (7 : ZMod 11954825999)^1764 = (4762621358 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^1764 = (7 : ZMod 11954825999)^(882+882) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h882] <;> first | rfl | (change ((1178323832 : ℕ) : ZMod 11954825999) * ((1178323832 : ℕ) : ZMod 11954825999) = ((4762621358 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h2850 : (7 : ZMod 11954825999)^2850 = (10718968570 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^2850 = (7 : ZMod 11954825999)^(1425+1425) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h1425] <;> first | rfl | (change ((9852020628 : ℕ) : ZMod 11954825999) * ((9852020628 : ℕ) : ZMod 11954825999) = ((10718968570 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h3308 : (7 : ZMod 11954825999)^3308 = (8060719127 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^3308 = (7 : ZMod 11954825999)^(1654+1654) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h1654] <;> first | rfl | (change ((6777159712 : ℕ) : ZMod 11954825999) * ((6777159712 : ℕ) : ZMod 11954825999) = ((8060719127 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h3528 : (7 : ZMod 11954825999)^3528 = (10623782277 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^3528 = (7 : ZMod 11954825999)^(1764+1764) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h1764] <;> first | rfl | (change ((4762621358 : ℕ) : ZMod 11954825999) * ((4762621358 : ℕ) : ZMod 11954825999) = ((10623782277 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h5700 : (7 : ZMod 11954825999)^5700 = (344691624 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^5700 = (7 : ZMod 11954825999)^(2850+2850) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h2850] <;> first | rfl | (change ((10718968570 : ℕ) : ZMod 11954825999) * ((10718968570 : ℕ) : ZMod 11954825999) = ((344691624 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h6617 : (7 : ZMod 11954825999)^6617 = (4608808707 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^6617 = (7 : ZMod 11954825999)^(3308+3308+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h3308] <;> first | rfl | (change ((8060719127 : ℕ) : ZMod 11954825999) * ((8060719127 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((4608808707 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h7056 : (7 : ZMod 11954825999)^7056 = (7658738956 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^7056 = (7 : ZMod 11954825999)^(3528+3528) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h3528] <;> first | rfl | (change ((10623782277 : ℕ) : ZMod 11954825999) * ((10623782277 : ℕ) : ZMod 11954825999) = ((7658738956 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h11401 : (7 : ZMod 11954825999)^11401 = (11099094708 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^11401 = (7 : ZMod 11954825999)^(5700+5700+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h5700] <;> first | rfl | (change ((344691624 : ℕ) : ZMod 11954825999) * ((344691624 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((11099094708 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h13235 : (7 : ZMod 11954825999)^13235 = (11312673800 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^13235 = (7 : ZMod 11954825999)^(6617+6617+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h6617] <;> first | rfl | (change ((4608808707 : ℕ) : ZMod 11954825999) * ((4608808707 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((11312673800 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h14113 : (7 : ZMod 11954825999)^14113 = (4632961763 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^14113 = (7 : ZMod 11954825999)^(7056+7056+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h7056] <;> first | rfl | (change ((7658738956 : ℕ) : ZMod 11954825999) * ((7658738956 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((4632961763 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h22802 : (7 : ZMod 11954825999)^22802 = (8222788273 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^22802 = (7 : ZMod 11954825999)^(11401+11401) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h11401] <;> first | rfl | (change ((11099094708 : ℕ) : ZMod 11954825999) * ((11099094708 : ℕ) : ZMod 11954825999) = ((8222788273 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h26470 : (7 : ZMod 11954825999)^26470 = (7640692737 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^26470 = (7 : ZMod 11954825999)^(13235+13235) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h13235] <;> first | rfl | (change ((11312673800 : ℕ) : ZMod 11954825999) * ((11312673800 : ℕ) : ZMod 11954825999) = ((7640692737 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h28226 : (7 : ZMod 11954825999)^28226 = (1567003712 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^28226 = (7 : ZMod 11954825999)^(14113+14113) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h14113] <;> first | rfl | (change ((4632961763 : ℕ) : ZMod 11954825999) * ((4632961763 : ℕ) : ZMod 11954825999) = ((1567003712 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h45604 : (7 : ZMod 11954825999)^45604 = (2380298415 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^45604 = (7 : ZMod 11954825999)^(22802+22802) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h22802] <;> first | rfl | (change ((8222788273 : ℕ) : ZMod 11954825999) * ((8222788273 : ℕ) : ZMod 11954825999) = ((2380298415 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h52941 : (7 : ZMod 11954825999)^52941 = (440225284 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^52941 = (7 : ZMod 11954825999)^(26470+26470+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h26470] <;> first | rfl | (change ((7640692737 : ℕ) : ZMod 11954825999) * ((7640692737 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((440225284 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h56453 : (7 : ZMod 11954825999)^56453 = (2978668530 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^56453 = (7 : ZMod 11954825999)^(28226+28226+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h28226] <;> first | rfl | (change ((1567003712 : ℕ) : ZMod 11954825999) * ((1567003712 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((2978668530 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h91208 : (7 : ZMod 11954825999)^91208 = (6697130068 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^91208 = (7 : ZMod 11954825999)^(45604+45604) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h45604] <;> first | rfl | (change ((2380298415 : ℕ) : ZMod 11954825999) * ((2380298415 : ℕ) : ZMod 11954825999) = ((6697130068 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h105883 : (7 : ZMod 11954825999)^105883 = (10185526781 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^105883 = (7 : ZMod 11954825999)^(52941+52941+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h52941] <;> first | rfl | (change ((440225284 : ℕ) : ZMod 11954825999) * ((440225284 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((10185526781 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h112906 : (7 : ZMod 11954825999)^112906 = (6310358968 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^112906 = (7 : ZMod 11954825999)^(56453+56453) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h56453] <;> first | rfl | (change ((2978668530 : ℕ) : ZMod 11954825999) * ((2978668530 : ℕ) : ZMod 11954825999) = ((6310358968 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h182416 : (7 : ZMod 11954825999)^182416 = (9512327359 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^182416 = (7 : ZMod 11954825999)^(91208+91208) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h91208] <;> first | rfl | (change ((6697130068 : ℕ) : ZMod 11954825999) * ((6697130068 : ℕ) : ZMod 11954825999) = ((9512327359 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h211766 : (7 : ZMod 11954825999)^211766 = (10338531583 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^211766 = (7 : ZMod 11954825999)^(105883+105883) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h105883] <;> first | rfl | (change ((10185526781 : ℕ) : ZMod 11954825999) * ((10185526781 : ℕ) : ZMod 11954825999) = ((10338531583 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h364832 : (7 : ZMod 11954825999)^364832 = (3070318160 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^364832 = (7 : ZMod 11954825999)^(182416+182416) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h182416] <;> first | rfl | (change ((9512327359 : ℕ) : ZMod 11954825999) * ((9512327359 : ℕ) : ZMod 11954825999) = ((3070318160 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h729664 : (7 : ZMod 11954825999)^729664 = (11852985190 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^729664 = (7 : ZMod 11954825999)^(364832+364832) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h364832] <;> first | rfl | (change ((3070318160 : ℕ) : ZMod 11954825999) * ((3070318160 : ℕ) : ZMod 11954825999) = ((11852985190 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h1459329 : (7 : ZMod 11954825999)^1459329 = (7280662299 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^1459329 = (7 : ZMod 11954825999)^(729664+729664+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h729664] <;> first | rfl | (change ((11852985190 : ℕ) : ZMod 11954825999) * ((11852985190 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((7280662299 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h2918658 : (7 : ZMod 11954825999)^2918658 = (4280808262 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^2918658 = (7 : ZMod 11954825999)^(1459329+1459329) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h1459329] <;> first | rfl | (change ((7280662299 : ℕ) : ZMod 11954825999) * ((7280662299 : ℕ) : ZMod 11954825999) = ((4280808262 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h5837317 : (7 : ZMod 11954825999)^5837317 = (9322851844 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^5837317 = (7 : ZMod 11954825999)^(2918658+2918658+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h2918658] <;> first | rfl | (change ((4280808262 : ℕ) : ZMod 11954825999) * ((4280808262 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((9322851844 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h11674634 : (7 : ZMod 11954825999)^11674634 = (9374189380 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^11674634 = (7 : ZMod 11954825999)^(5837317+5837317) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h5837317] <;> first | rfl | (change ((9322851844 : ℕ) : ZMod 11954825999) * ((9322851844 : ℕ) : ZMod 11954825999) = ((9374189380 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h23349269 : (7 : ZMod 11954825999)^23349269 = (574416240 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^23349269 = (7 : ZMod 11954825999)^(11674634+11674634+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h11674634] <;> first | rfl | (change ((9374189380 : ℕ) : ZMod 11954825999) * ((9374189380 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((574416240 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h46698539 : (7 : ZMod 11954825999)^46698539 = (8061709679 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^46698539 = (7 : ZMod 11954825999)^(23349269+23349269+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h23349269] <;> first | rfl | (change ((574416240 : ℕ) : ZMod 11954825999) * ((574416240 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((8061709679 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h93397078 : (7 : ZMod 11954825999)^93397078 = (2810596598 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^93397078 = (7 : ZMod 11954825999)^(46698539+46698539) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h46698539] <;> first | rfl | (change ((8061709679 : ℕ) : ZMod 11954825999) * ((8061709679 : ℕ) : ZMod 11954825999) = ((2810596598 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h186794156 : (7 : ZMod 11954825999)^186794156 = (2854840862 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^186794156 = (7 : ZMod 11954825999)^(93397078+93397078) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h93397078] <;> first | rfl | (change ((2810596598 : ℕ) : ZMod 11954825999) * ((2810596598 : ℕ) : ZMod 11954825999) = ((2854840862 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h373588312 : (7 : ZMod 11954825999)^373588312 = (505887827 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^373588312 = (7 : ZMod 11954825999)^(186794156+186794156) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h186794156] <;> first | rfl | (change ((2854840862 : ℕ) : ZMod 11954825999) * ((2854840862 : ℕ) : ZMod 11954825999) = ((505887827 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h747176624 : (7 : ZMod 11954825999)^747176624 = (10216577391 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^747176624 = (7 : ZMod 11954825999)^(373588312+373588312) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h373588312] <;> first | rfl | (change ((505887827 : ℕ) : ZMod 11954825999) * ((505887827 : ℕ) : ZMod 11954825999) = ((10216577391 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h1494353249 : (7 : ZMod 11954825999)^1494353249 = (1112478290 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^1494353249 = (7 : ZMod 11954825999)^(747176624+747176624+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h747176624] <;> first | rfl | (change ((10216577391 : ℕ) : ZMod 11954825999) * ((10216577391 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((1112478290 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h2988706499 : (7 : ZMod 11954825999)^2988706499 = (5438236673 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^2988706499 = (7 : ZMod 11954825999)^(1494353249+1494353249+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h1494353249] <;> first | rfl | (change ((1112478290 : ℕ) : ZMod 11954825999) * ((1112478290 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((5438236673 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h5977412999 : (7 : ZMod 11954825999)^5977412999 = (11954825998 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^5977412999 = (7 : ZMod 11954825999)^(2988706499+2988706499+1) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_succ, pow_add, h2988706499] <;> first | rfl | (change ((5438236673 : ℕ) : ZMod 11954825999) * ((5438236673 : ℕ) : ZMod 11954825999) * ((7 : ℕ) : ZMod 11954825999) = ((11954825998 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  have h11954825998 : (7 : ZMod 11954825999)^11954825998 = (1 : ZMod 11954825999) := by
    calc
      (7 : ZMod 11954825999)^11954825998 = (7 : ZMod 11954825999)^(5977412999+5977412999) := congrArg (fun k : ℕ => (7 : ZMod 11954825999)^k) (by decide)
      _ = _ := by
        rw [pow_add, h5977412999] <;> first | rfl | (change ((11954825998 : ℕ) : ZMod 11954825999) * ((11954825998 : ℕ) : ZMod 11954825999) = ((1 : ℕ) : ZMod 11954825999); rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide))
  refine ⟨h11954825998, ?_, ?_, ?_⟩
  · rw [h5977412999] <;> decide
  · rw [h211766] <;> decide
  · rw [h112906] <;> decide

theorem prime_seven_exception : Nat.Prime 11954825999 := by
  obtain ⟨h, h2, h5, h1⟩ := seven_order_witness
  refine lucas_primality _ 7 h ?_
  intro q hq hqd
  have hf : 11954825999 - 1 = 2 * (56453 * 105883) := by decide
  rw [hf] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with hq' | hq' | hq'
  · obtain rfl := (Nat.dvd_prime_two_le Nat.prime_two hq.two_le).mp hq'
    exact h2
  · obtain rfl := (Nat.dvd_prime_two_le (by norm_num : Nat.Prime 56453) hq.two_le).mp hq'
    exact h5
  · obtain rfl := (Nat.dvd_prime_two_le (by norm_num : Nat.Prime 105883) hq.two_le).mp hq'
    exact h1

#print axioms prime_seven_exception
end SunDistinctPowers.EightLocal
