import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b32_0 (i : Fin 1) : fixed 32 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 32 (0+j.val) (0 >>> (3*j.val))=true) i)
theorem byMask32 (k : ℕ) (hk : k < 1) : fixed 32 k := by
  simpa only [Nat.zero_add] using b32_0 ⟨k,by omega⟩
private theorem b33_0 (i : Fin 1) : fixed 33 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 33 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask33 (k : ℕ) (hk : k < 1) : fixed 33 k := by
  simpa only [Nat.zero_add] using b33_0 ⟨k,by omega⟩
private theorem b34_0 (i : Fin 1) : fixed 34 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 34 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask34 (k : ℕ) (hk : k < 1) : fixed 34 k := by
  simpa only [Nat.zero_add] using b34_0 ⟨k,by omega⟩
private theorem b35_0 (i : Fin 8) : fixed 35 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 35 (0+j.val) (4203671346925965677056 >>> (9*j.val))=true) i)
theorem byMask35 (k : ℕ) (hk : k < 8) : fixed 35 k := by
  simpa only [Nat.zero_add] using b35_0 ⟨k,by omega⟩
private theorem b36_0 (i : Fin 1) : fixed 36 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 36 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask36 (k : ℕ) (hk : k < 1) : fixed 36 k := by
  simpa only [Nat.zero_add] using b36_0 ⟨k,by omega⟩
private theorem b37_0 (i : Fin 8) : fixed 37 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 37 (0+j.val) (4656373181472037147136 >>> (9*j.val))=true) i)
theorem byMask37 (k : ℕ) (hk : k < 8) : fixed 37 k := by
  simpa only [Nat.zero_add] using b37_0 ⟨k,by omega⟩
private theorem b38_0 (i : Fin 8) : fixed 38 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 38 (0+j.val) (4656374410975580819456 >>> (9*j.val))=true) i)
theorem byMask38 (k : ℕ) (hk : k < 8) : fixed 38 k := by
  simpa only [Nat.zero_add] using b38_0 ⟨k,by omega⟩
private theorem b39_0 (i : Fin 8) : fixed 39 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 39 (0+j.val) (78006545930860703384468717568 >>> (12*j.val))=true) i)
theorem byMask39 (k : ℕ) (hk : k < 8) : fixed 39 k := by
  simpa only [Nat.zero_add] using b39_0 ⟨k,by omega⟩
private theorem b40_0 (i : Fin 1) : fixed 40 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 40 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask40 (k : ℕ) (hk : k < 1) : fixed 40 k := by
  simpa only [Nat.zero_add] using b40_0 ⟨k,by omega⟩
private theorem b41_0 (i : Fin 8) : fixed 41 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 41 (0+j.val) (4656373181446703055360 >>> (9*j.val))=true) i)
theorem byMask41 (k : ℕ) (hk : k < 8) : fixed 41 k := by
  simpa only [Nat.zero_add] using b41_0 ⟨k,by omega⟩
private theorem b42_0 (i : Fin 8) : fixed 42 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 42 (0+j.val) (4656374411000914939904 >>> (9*j.val))=true) i)
theorem byMask42 (k : ℕ) (hk : k < 8) : fixed 42 k := by
  simpa only [Nat.zero_add] using b42_0 ⟨k,by omega⟩
private theorem b43_0 (i : Fin 8) : fixed 43 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 43 (0+j.val) (78006545930860611040524369920 >>> (12*j.val))=true) i)
theorem byMask43 (k : ℕ) (hk : k < 8) : fixed 43 k := by
  simpa only [Nat.zero_add] using b43_0 ⟨k,by omega⟩
private theorem b44_0 (i : Fin 8) : fixed 44 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 44 (0+j.val) (4204427949716640633344 >>> (9*j.val))=true) i)
theorem byMask44 (k : ℕ) (hk : k < 8) : fixed 44 k := by
  simpa only [Nat.zero_add] using b44_0 ⟨k,by omega⟩
private theorem b45_0 (i : Fin 8) : fixed 45 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 45 (0+j.val) (70424160648558117460482461696 >>> (12*j.val))=true) i)
theorem byMask45 (k : ℕ) (hk : k < 8) : fixed 45 k := by
  simpa only [Nat.zero_add] using b45_0 ⟨k,by omega⟩
private theorem b46_0 (i : Fin 8) : fixed 46 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 46 (0+j.val) (70424163230597896164545429504 >>> (12*j.val))=true) i)
theorem byMask46 (k : ℕ) (hk : k < 8) : fixed 46 k := by
  simpa only [Nat.zero_add] using b46_0 ⟨k,by omega⟩
private theorem b47_0 (i : Fin 16) : fixed 47 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 47 (0+j.val) (273008331171173131337589128381776761862388804464145389133037396320845824 >>> (15*j.val))=true) i)
private theorem b47_16 (i : Fin 16) : fixed 47 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 47 (16+j.val) (1653155922207128339922013196770736614833867785857657609335782531026714754 >>> (15*j.val))=true) i)
private theorem b47_32 (i : Fin 16) : fixed 47 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 47 (32+j.val) (1756809338411161037577498223584015065672673514833820318399169074531961088 >>> (15*j.val))=true) i)
private theorem b47_48 (i : Fin 16) : fixed 47 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 47 (48+j.val) (1763826510783440459112816718293998711902125108620384115794803271905012736 >>> (15*j.val))=true) i)
theorem byMask47 (k : ℕ) (hk : k < 64) : fixed 47 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b47_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b47_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b47_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b47_48 ⟨k-48,by omega⟩
end Sun34.Cube
