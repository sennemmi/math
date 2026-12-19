import Mathlib
namespace SunDistinctPowers.EightLocal
def WeightProducts (d : ℕ) (x : List ℕ) : List ℕ :=
  List.zipWith (fun i a => (i * a) % d) [1,2,3,4,5,6,7,8] x
theorem leaf_0 : ∃ b : List ℕ, b.Perm [1,2,3,4,6,12,72,73] ∧ (WeightProducts 143 b).Nodup := ⟨[1,2,3,4,6,12,72,73], by decide, by decide⟩
#print axioms leaf_0
theorem leaf_1 : ∃ b : List ℕ, b.Perm [1,6,12,18,24,36,48,72] ∧ (WeightProducts 143 b).Nodup := ⟨[1,6,12,18,24,36,48,72], by decide, by decide⟩
#print axioms leaf_1
theorem leaf_2 : ∃ b : List ℕ, b.Perm [1,2,4,8,48,49,96,98] ∧ (WeightProducts 143 b).Nodup := ⟨[1,2,4,8,48,49,96,98], by decide, by decide⟩
#print axioms leaf_2
theorem leaf_3 : ∃ b : List ℕ, b.Perm [1,2,3,6,36,72,73,108] ∧ (WeightProducts 143 b).Nodup := ⟨[1,2,3,6,36,72,73,108], by decide, by decide⟩
#print axioms leaf_3
theorem leaf_4 : ∃ b : List ℕ, b.Perm [1,2,3,4,6,8,12,24] ∧ (WeightProducts 143 b).Nodup := ⟨[1,2,3,4,6,8,12,24], by decide, by decide⟩
#print axioms leaf_4
theorem leaf_5 : ∃ b : List ℕ, b.Perm [1,2,4,24,48,49,72,96] ∧ (WeightProducts 143 b).Nodup := ⟨[1,2,4,24,48,49,72,96], by decide, by decide⟩
#print axioms leaf_5
theorem leaf_6 : ∃ b : List ℕ, b.Perm [1,2,12,24,36,48,72,96] ∧ (WeightProducts 143 b).Nodup := ⟨[1,2,12,24,36,48,72,96], by decide, by decide⟩
#print axioms leaf_6
theorem leaf_7 : ∃ b : List ℕ, b.Perm [1,3,18,36,54,72,73,108] ∧ (WeightProducts 143 b).Nodup := ⟨[1,3,18,54,36,72,108,73], by decide, by decide⟩
#print axioms leaf_7
theorem leaf_8 : ∃ b : List ℕ, b.Perm [1,39,47,78,94,117,125,156] ∧ (WeightProducts 187 b).Nodup := ⟨[1,39,47,78,94,125,117,156], by decide, by decide⟩
#print axioms leaf_8
theorem leaf_9 : ∃ b : List ℕ, b.Perm [1,2,3,4,6,12,94,95] ∧ (WeightProducts 187 b).Nodup := ⟨[1,2,3,4,6,12,94,95], by decide, by decide⟩
#print axioms leaf_9
theorem leaf_10 : ∃ b : List ℕ, b.Perm [1,2,4,8,63,65,125,126] ∧ (WeightProducts 187 b).Nodup := ⟨[1,2,4,8,63,65,125,126], by decide, by decide⟩
#print axioms leaf_10
theorem leaf_11 : ∃ b : List ℕ, b.Perm [1,2,3,6,47,94,95,141] ∧ (WeightProducts 187 b).Nodup := ⟨[1,2,3,6,47,94,95,141], by decide, by decide⟩
#print axioms leaf_11
theorem leaf_12 : ∃ b : List ℕ, b.Perm [1,3,47,94,95,117,141,164] ∧ (WeightProducts 187 b).Nodup := ⟨[1,3,47,94,95,141,117,164], by decide, by decide⟩
#print axioms leaf_12
theorem leaf_13 : ∃ b : List ℕ, b.Perm [1,2,47,63,78,94,125,156] ∧ (WeightProducts 187 b).Nodup := ⟨[1,2,47,63,78,94,125,156], by decide, by decide⟩
#print axioms leaf_13
theorem leaf_14 : ∃ b : List ℕ, b.Perm [1,2,4,63,94,125,126,156] ∧ (WeightProducts 187 b).Nodup := ⟨[1,2,4,63,94,125,126,156], by decide, by decide⟩
#print axioms leaf_14
theorem leaf_15 : ∃ b : List ℕ, b.Perm [1,2,3,4,6,8,12,24] ∧ (WeightProducts 187 b).Nodup := ⟨[1,2,3,4,6,8,12,24], by decide, by decide⟩
#print axioms leaf_15
theorem leaf_16 : ∃ b : List ℕ, b.Perm [1,53,85,105,131,157,170,183] ∧ (WeightProducts 209 b).Nodup := ⟨[1,53,85,105,157,170,183,131], by decide, by decide⟩
#print axioms leaf_16
theorem leaf_17 : ∃ b : List ℕ, b.Perm [1,2,4,71,75,105,140,142] ∧ (WeightProducts 209 b).Nodup := ⟨[1,2,4,71,75,105,140,142], by decide, by decide⟩
#print axioms leaf_17
theorem leaf_18 : ∃ b : List ℕ, b.Perm [1,2,4,8,71,75,142,150] ∧ (WeightProducts 209 b).Nodup := ⟨[1,2,4,8,71,142,75,150], by decide, by decide⟩
#print axioms leaf_18
theorem leaf_19 : ∃ b : List ℕ, b.Perm [1,2,70,71,105,140,142,157] ∧ (WeightProducts 209 b).Nodup := ⟨[1,2,105,70,71,142,140,157], by decide, by decide⟩
#print axioms leaf_19
theorem leaf_20 : ∃ b : List ℕ, b.Perm [1,35,70,71,105,140,157,183] ∧ (WeightProducts 209 b).Nodup := ⟨[1,35,71,70,105,157,183,140], by decide, by decide⟩
#print axioms leaf_20
theorem leaf_21 : ∃ b : List ℕ, b.Perm [1,2,53,105,106,131,157,170] ∧ (WeightProducts 209 b).Nodup := ⟨[1,2,53,105,106,157,170,131], by decide, by decide⟩
#print axioms leaf_21
theorem leaf_22 : ∃ b : List ℕ, b.Perm [1,2,3,4,6,8,53,106] ∧ (WeightProducts 209 b).Nodup := ⟨[1,2,3,4,6,8,53,106], by decide, by decide⟩
#print axioms leaf_22
theorem leaf_23 : ∃ b : List ℕ, b.Perm [1,2,3,4,53,105,106,131] ∧ (WeightProducts 209 b).Nodup := ⟨[1,2,3,4,53,105,131,106], by decide, by decide⟩
#print axioms leaf_23
theorem leaf_24 : ∃ b : List ℕ, b.Perm [1,2,4,75,79,111,148,150] ∧ (WeightProducts 221 b).Nodup := ⟨[1,2,4,75,79,111,148,150], by decide, by decide⟩
#print axioms leaf_24
theorem leaf_25 : ∃ b : List ℕ, b.Perm [1,7,14,28,56,83,111,166] ∧ (WeightProducts 221 b).Nodup := ⟨[1,7,14,28,56,83,111,166], by decide, by decide⟩
#print axioms leaf_25
theorem leaf_26 : ∃ b : List ℕ, b.Perm [1,2,74,75,111,148,150,166] ∧ (WeightProducts 221 b).Nodup := ⟨[1,2,111,74,75,150,148,166], by decide, by decide⟩
#print axioms leaf_26
theorem leaf_27 : ∃ b : List ℕ, b.Perm [1,2,4,8,75,79,150,158] ∧ (WeightProducts 221 b).Nodup := ⟨[1,2,4,8,75,150,79,158], by decide, by decide⟩
#print axioms leaf_27
theorem leaf_28 : ∃ b : List ℕ, b.Perm [1,37,74,75,83,111,148,166] ∧ (WeightProducts 221 b).Nodup := ⟨[1,37,75,74,83,111,148,166], by decide, by decide⟩
#print axioms leaf_28
theorem leaf_29 : ∃ b : List ℕ, b.Perm [1,2,14,28,56,111,112,166] ∧ (WeightProducts 221 b).Nodup := ⟨[1,2,14,28,56,111,112,166], by decide, by decide⟩
#print axioms leaf_29
theorem leaf_30 : ∃ b : List ℕ, b.Perm [1,2,3,4,6,8,56,112] ∧ (WeightProducts 221 b).Nodup := ⟨[1,2,3,4,6,8,56,112], by decide, by decide⟩
#print axioms leaf_30
theorem leaf_31 : ∃ b : List ℕ, b.Perm [1,2,3,4,28,56,111,112] ∧ (WeightProducts 221 b).Nodup := ⟨[1,2,3,4,28,56,111,112], by decide, by decide⟩
#print axioms leaf_31
theorem leaf_32 : ∃ b : List ℕ, b.Perm [1,2,4,83,85,124,166,170] ∧ (WeightProducts 247 b).Nodup := ⟨[1,2,4,83,85,124,166,170], by decide, by decide⟩
#print axioms leaf_32
theorem leaf_33 : ∃ b : List ℕ, b.Perm [1,31,62,85,93,124,170,186] ∧ (WeightProducts 247 b).Nodup := ⟨[1,31,62,85,93,124,170,186], by decide, by decide⟩
#print axioms leaf_33
theorem leaf_34 : ∃ b : List ℕ, b.Perm [1,2,62,83,85,124,165,166] ∧ (WeightProducts 247 b).Nodup := ⟨[1,2,62,83,85,124,165,166], by decide, by decide⟩
#print axioms leaf_34
theorem leaf_35 : ∃ b : List ℕ, b.Perm [1,31,62,83,124,165,166,206] ∧ (WeightProducts 247 b).Nodup := ⟨[1,31,62,83,124,165,166,206], by decide, by decide⟩
#print axioms leaf_35
theorem leaf_36 : ∃ b : List ℕ, b.Perm [1,2,4,8,85,93,166,170] ∧ (WeightProducts 247 b).Nodup := ⟨[1,2,4,8,85,93,166,170], by decide, by decide⟩
#print axioms leaf_36
theorem leaf_37 : ∃ b : List ℕ, b.Perm [1,2,62,93,124,125,170,186] ∧ (WeightProducts 247 b).Nodup := ⟨[1,2,62,93,124,125,170,186], by decide, by decide⟩
#print axioms leaf_37
theorem leaf_38 : ∃ b : List ℕ, b.Perm [1,2,3,4,6,8,125,186] ∧ (WeightProducts 247 b).Nodup := ⟨[1,2,3,4,6,8,125,186], by decide, by decide⟩
#print axioms leaf_38
theorem leaf_39 : ∃ b : List ℕ, b.Perm [1,2,3,4,93,124,125,186] ∧ (WeightProducts 247 b).Nodup := ⟨[1,2,3,4,93,124,125,186], by decide, by decide⟩
#print axioms leaf_39
theorem leaf_40 : ∃ b : List ℕ, b.Perm [1,2,4,85,87,127,170,174] ∧ (WeightProducts 253 b).Nodup := ⟨[1,2,4,85,87,127,170,174], by decide, by decide⟩
#print axioms leaf_40
theorem leaf_41 : ∃ b : List ℕ, b.Perm [1,8,16,32,64,95,127,190] ∧ (WeightProducts 253 b).Nodup := ⟨[1,8,16,32,64,95,127,190], by decide, by decide⟩
#print axioms leaf_41
theorem leaf_42 : ∃ b : List ℕ, b.Perm [1,2,85,87,127,169,170,190] ∧ (WeightProducts 253 b).Nodup := ⟨[1,2,85,87,127,170,190,169], by decide, by decide⟩
#print axioms leaf_42
theorem leaf_43 : ∃ b : List ℕ, b.Perm [1,2,4,8,87,95,170,174] ∧ (WeightProducts 253 b).Nodup := ⟨[1,2,4,8,87,95,170,174], by decide, by decide⟩
#print axioms leaf_43
theorem leaf_44 : ∃ b : List ℕ, b.Perm [1,85,95,127,169,170,190,211] ∧ (WeightProducts 253 b).Nodup := ⟨[1,85,95,127,169,190,211,170], by decide, by decide⟩
#print axioms leaf_44
theorem leaf_45 : ∃ b : List ℕ, b.Perm [1,2,16,32,64,127,128,190] ∧ (WeightProducts 253 b).Nodup := ⟨[1,2,16,32,64,127,128,190], by decide, by decide⟩
#print axioms leaf_45
theorem leaf_46 : ∃ b : List ℕ, b.Perm [1,2,3,4,6,8,64,128] ∧ (WeightProducts 253 b).Nodup := ⟨[1,2,3,4,6,8,64,128], by decide, by decide⟩
#print axioms leaf_46
theorem leaf_47 : ∃ b : List ℕ, b.Perm [1,2,3,4,32,64,127,128] ∧ (WeightProducts 253 b).Nodup := ⟨[1,2,3,4,32,64,127,128], by decide, by decide⟩
#print axioms leaf_47
end SunDistinctPowers.EightLocal
