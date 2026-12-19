import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b0_0 (i : Fin 1) : fixed 0 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 0 (0+j.val) (0 >>> (0*j.val))=true) i)
theorem byMask0 (k : ℕ) (hk : k < 1) : fixed 0 k := by
  simpa only [Nat.zero_add] using b0_0 ⟨k,by omega⟩
private theorem b1_0 (i : Fin 1) : fixed 1 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 1 (0+j.val) (0 >>> (3*j.val))=true) i)
theorem byMask1 (k : ℕ) (hk : k < 1) : fixed 1 k := by
  simpa only [Nat.zero_add] using b1_0 ⟨k,by omega⟩
private theorem b2_0 (i : Fin 1) : fixed 2 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 2 (0+j.val) (0 >>> (3*j.val))=true) i)
theorem byMask2 (k : ℕ) (hk : k < 1) : fixed 2 k := by
  simpa only [Nat.zero_add] using b2_0 ⟨k,by omega⟩
private theorem b3_0 (i : Fin 1) : fixed 3 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 3 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask3 (k : ℕ) (hk : k < 1) : fixed 3 k := by
  simpa only [Nat.zero_add] using b3_0 ⟨k,by omega⟩
private theorem b4_0 (i : Fin 1) : fixed 4 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 4 (0+j.val) (0 >>> (3*j.val))=true) i)
theorem byMask4 (k : ℕ) (hk : k < 1) : fixed 4 k := by
  simpa only [Nat.zero_add] using b4_0 ⟨k,by omega⟩
private theorem b5_0 (i : Fin 1) : fixed 5 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 5 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask5 (k : ℕ) (hk : k < 1) : fixed 5 k := by
  simpa only [Nat.zero_add] using b5_0 ⟨k,by omega⟩
private theorem b6_0 (i : Fin 1) : fixed 6 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 6 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask6 (k : ℕ) (hk : k < 1) : fixed 6 k := by
  simpa only [Nat.zero_add] using b6_0 ⟨k,by omega⟩
private theorem b7_0 (i : Fin 8) : fixed 7 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 7 (0+j.val) (4656374412925089616384 >>> (9*j.val))=true) i)
theorem byMask7 (k : ℕ) (hk : k < 8) : fixed 7 k := by
  simpa only [Nat.zero_add] using b7_0 ⟨k,by omega⟩
private theorem b8_0 (i : Fin 1) : fixed 8 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 8 (0+j.val) (0 >>> (3*j.val))=true) i)
theorem byMask8 (k : ℕ) (hk : k < 1) : fixed 8 k := by
  simpa only [Nat.zero_add] using b8_0 ⟨k,by omega⟩
private theorem b9_0 (i : Fin 1) : fixed 9 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 9 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask9 (k : ℕ) (hk : k < 1) : fixed 9 k := by
  simpa only [Nat.zero_add] using b9_0 ⟨k,by omega⟩
private theorem b10_0 (i : Fin 1) : fixed 10 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 10 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask10 (k : ℕ) (hk : k < 1) : fixed 10 k := by
  simpa only [Nat.zero_add] using b10_0 ⟨k,by omega⟩
private theorem b11_0 (i : Fin 8) : fixed 11 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 11 (0+j.val) (4203671345001823998464 >>> (9*j.val))=true) i)
theorem byMask11 (k : ℕ) (hk : k < 8) : fixed 11 k := by
  simpa only [Nat.zero_add] using b11_0 ⟨k,by omega⟩
private theorem b12_0 (i : Fin 1) : fixed 12 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 12 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask12 (k : ℕ) (hk : k < 1) : fixed 12 k := by
  simpa only [Nat.zero_add] using b12_0 ⟨k,by omega⟩
private theorem b13_0 (i : Fin 8) : fixed 13 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 13 (0+j.val) (4203671345001791000576 >>> (9*j.val))=true) i)
theorem byMask13 (k : ℕ) (hk : k < 8) : fixed 13 k := by
  simpa only [Nat.zero_add] using b13_0 ⟨k,by omega⟩
private theorem b14_0 (i : Fin 8) : fixed 14 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 14 (0+j.val) (582046801615666057216 >>> (9*j.val))=true) i)
theorem byMask14 (k : ℕ) (hk : k < 8) : fixed 14 k := by
  simpa only [Nat.zero_add] using b14_0 ⟨k,by omega⟩
private theorem b15_0 (i : Fin 8) : fixed 15 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 15 (0+j.val) (78006546294606221287421640704 >>> (12*j.val))=true) i)
theorem byMask15 (k : ℕ) (hk : k < 8) : fixed 15 k := by
  simpa only [Nat.zero_add] using b15_0 ⟨k,by omega⟩
end Sun34.Cube
