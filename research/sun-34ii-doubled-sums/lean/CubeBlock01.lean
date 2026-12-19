import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b16_0 (i : Fin 1) : fixed 16 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 16 (0+j.val) (0 >>> (3*j.val))=true) i)
theorem byMask16 (k : ℕ) (hk : k < 1) : fixed 16 k := by
  simpa only [Nat.zero_add] using b16_0 ⟨k,by omega⟩
private theorem b17_0 (i : Fin 1) : fixed 17 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 17 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask17 (k : ℕ) (hk : k < 1) : fixed 17 k := by
  simpa only [Nat.zero_add] using b17_0 ⟨k,by omega⟩
private theorem b18_0 (i : Fin 1) : fixed 18 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 18 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask18 (k : ℕ) (hk : k < 1) : fixed 18 k := by
  simpa only [Nat.zero_add] using b18_0 ⟨k,by omega⟩
private theorem b19_0 (i : Fin 8) : fixed 19 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 19 (0+j.val) (4656374411000947937792 >>> (9*j.val))=true) i)
theorem byMask19 (k : ℕ) (hk : k < 8) : fixed 19 k := by
  simpa only [Nat.zero_add] using b19_0 ⟨k,by omega⟩
private theorem b20_0 (i : Fin 1) : fixed 20 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 20 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask20 (k : ℕ) (hk : k < 1) : fixed 20 k := by
  simpa only [Nat.zero_add] using b20_0 ⟨k,by omega⟩
private theorem b21_0 (i : Fin 8) : fixed 21 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 21 (0+j.val) (4656374411000914939904 >>> (9*j.val))=true) i)
theorem byMask21 (k : ℕ) (hk : k < 8) : fixed 21 k := by
  simpa only [Nat.zero_add] using b21_0 ⟨k,by omega⟩
private theorem b22_0 (i : Fin 8) : fixed 22 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 22 (0+j.val) (4656373181446703055360 >>> (9*j.val))=true) i)
theorem byMask22 (k : ℕ) (hk : k < 8) : fixed 22 k := by
  simpa only [Nat.zero_add] using b22_0 ⟨k,by omega⟩
private theorem b23_0 (i : Fin 8) : fixed 23 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 23 (0+j.val) (78006545971220746444455804928 >>> (12*j.val))=true) i)
theorem byMask23 (k : ℕ) (hk : k < 8) : fixed 23 k := by
  simpa only [Nat.zero_add] using b23_0 ⟨k,by omega⟩
private theorem b24_0 (i : Fin 1) : fixed 24 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 24 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask24 (k : ℕ) (hk : k < 1) : fixed 24 k := by
  simpa only [Nat.zero_add] using b24_0 ⟨k,by omega⟩
private theorem b25_0 (i : Fin 8) : fixed 25 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 25 (0+j.val) (4656374410975580819456 >>> (9*j.val))=true) i)
theorem byMask25 (k : ℕ) (hk : k < 8) : fixed 25 k := by
  simpa only [Nat.zero_add] using b25_0 ⟨k,by omega⟩
private theorem b26_0 (i : Fin 8) : fixed 26 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 26 (0+j.val) (4656373181472037147136 >>> (9*j.val))=true) i)
theorem byMask26 (k : ℕ) (hk : k < 8) : fixed 26 k := by
  simpa only [Nat.zero_add] using b26_0 ⟨k,by omega⟩
private theorem b27_0 (i : Fin 8) : fixed 27 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 27 (0+j.val) (78006545971220838788400152576 >>> (12*j.val))=true) i)
theorem byMask27 (k : ℕ) (hk : k < 8) : fixed 27 k := by
  simpa only [Nat.zero_add] using b27_0 ⟨k,by omega⟩
private theorem b28_0 (i : Fin 8) : fixed 28 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 28 (0+j.val) (4655617808162294862336 >>> (9*j.val))=true) i)
theorem byMask28 (k : ℕ) (hk : k < 8) : fixed 28 k := by
  simpa only [Nat.zero_add] using b28_0 ⟨k,by omega⟩
private theorem b29_0 (i : Fin 8) : fixed 29 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 29 (0+j.val) (78004959578900615894434873344 >>> (12*j.val))=true) i)
theorem byMask29 (k : ℕ) (hk : k < 8) : fixed 29 k := by
  simpa only [Nat.zero_add] using b29_0 ⟨k,by omega⟩
private theorem b30_0 (i : Fin 8) : fixed 30 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 30 (0+j.val) (78004956674105889381224026112 >>> (12*j.val))=true) i)
theorem byMask30 (k : ℕ) (hk : k < 8) : fixed 30 k := by
  simpa only [Nat.zero_add] using b30_0 ⟨k,by omega⟩
private theorem b31_0 (i : Fin 16) : fixed 31 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 31 (0+j.val) (420583462409896330091182281222576389928958428652071791865804743157743616 >>> (15*j.val))=true) i)
private theorem b31_16 (i : Fin 16) : fixed 31 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 31 (16+j.val) (1750912723424564117287962677099305920515765570780947044901851919238595600 >>> (15*j.val))=true) i)
private theorem b31_32 (i : Fin 16) : fixed 31 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 31 (32+j.val) (1710385105030786464160391373887923473130707890635012366626486216800110848 >>> (15*j.val))=true) i)
private theorem b31_48 (i : Fin 16) : fixed 31 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 31 (48+j.val) (1766468666143309956467119261356304024467922858133776826363617224410292608 >>> (15*j.val))=true) i)
theorem byMask31 (k : ℕ) (hk : k < 64) : fixed 31 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b31_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b31_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b31_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b31_48 ⟨k-48,by omega⟩
end Sun34.Cube
