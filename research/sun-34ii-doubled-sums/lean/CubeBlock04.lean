import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b64_0 (i : Fin 1) : fixed 64 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 64 (0+j.val) (0 >>> (3*j.val))=true) i)
theorem byMask64 (k : ℕ) (hk : k < 1) : fixed 64 k := by
  simpa only [Nat.zero_add] using b64_0 ⟨k,by omega⟩
private theorem b65_0 (i : Fin 1) : fixed 65 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 65 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask65 (k : ℕ) (hk : k < 1) : fixed 65 k := by
  simpa only [Nat.zero_add] using b65_0 ⟨k,by omega⟩
private theorem b66_0 (i : Fin 1) : fixed 66 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 66 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask66 (k : ℕ) (hk : k < 1) : fixed 66 k := by
  simpa only [Nat.zero_add] using b66_0 ⟨k,by omega⟩
private theorem b67_0 (i : Fin 8) : fixed 67 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 67 (0+j.val) (4655617808162294862336 >>> (9*j.val))=true) i)
theorem byMask67 (k : ℕ) (hk : k < 8) : fixed 67 k := by
  simpa only [Nat.zero_add] using b67_0 ⟨k,by omega⟩
private theorem b68_0 (i : Fin 1) : fixed 68 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 68 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask68 (k : ℕ) (hk : k < 1) : fixed 68 k := by
  simpa only [Nat.zero_add] using b68_0 ⟨k,by omega⟩
private theorem b69_0 (i : Fin 8) : fixed 69 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 69 (0+j.val) (4203671346925936345600 >>> (9*j.val))=true) i)
theorem byMask69 (k : ℕ) (hk : k < 8) : fixed 69 k := by
  simpa only [Nat.zero_add] using b69_0 ⟨k,by omega⟩
private theorem b70_0 (i : Fin 8) : fixed 70 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 70 (0+j.val) (4203671346903417127424 >>> (9*j.val))=true) i)
theorem byMask70 (k : ℕ) (hk : k < 8) : fixed 70 k := by
  simpa only [Nat.zero_add] using b70_0 ⟨k,by omega⟩
private theorem b71_0 (i : Fin 8) : fixed 71 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 71 (0+j.val) (70422378175996426756542205952 >>> (12*j.val))=true) i)
theorem byMask71 (k : ℕ) (hk : k < 8) : fixed 71 k := by
  simpa only [Nat.zero_add] using b71_0 ⟨k,by omega⟩
private theorem b72_0 (i : Fin 1) : fixed 72 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 72 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask72 (k : ℕ) (hk : k < 1) : fixed 72 k := by
  simpa only [Nat.zero_add] using b72_0 ⟨k,by omega⟩
private theorem b73_0 (i : Fin 8) : fixed 73 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 73 (0+j.val) (4203672576432294891520 >>> (9*j.val))=true) i)
theorem byMask73 (k : ℕ) (hk : k < 8) : fixed 73 k := by
  simpa only [Nat.zero_add] using b73_0 ⟨k,by omega⟩
private theorem b74_0 (i : Fin 8) : fixed 74 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 74 (0+j.val) (4203672576454814077440 >>> (9*j.val))=true) i)
theorem byMask74 (k : ℕ) (hk : k < 8) : fixed 74 k := by
  simpa only [Nat.zero_add] using b74_0 ⟨k,by omega⟩
private theorem b75_0 (i : Fin 8) : fixed 75 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 75 (0+j.val) (70422375230857318781321216000 >>> (12*j.val))=true) i)
theorem byMask75 (k : ℕ) (hk : k < 8) : fixed 75 k := by
  simpa only [Nat.zero_add] using b75_0 ⟨k,by omega⟩
private theorem b76_0 (i : Fin 8) : fixed 76 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 76 (0+j.val) (4656374411000947937792 >>> (9*j.val))=true) i)
theorem byMask76 (k : ℕ) (hk : k < 8) : fixed 76 k := by
  simpa only [Nat.zero_add] using b76_0 ⟨k,by omega⟩
private theorem b77_0 (i : Fin 8) : fixed 77 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 77 (0+j.val) (69474580656299536811177283584 >>> (12*j.val))=true) i)
theorem byMask77 (k : ℕ) (hk : k < 8) : fixed 77 k := by
  simpa only [Nat.zero_add] using b77_0 ⟨k,by omega⟩
private theorem b78_0 (i : Fin 8) : fixed 78 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 78 (0+j.val) (69474580656299642140988805120 >>> (12*j.val))=true) i)
theorem byMask78 (k : ℕ) (hk : k < 8) : fixed 78 k := by
  simpa only [Nat.zero_add] using b78_0 ⟨k,by omega⟩
private theorem b79_0 (i : Fin 16) : fixed 79 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 79 (0+j.val) (417190033898667962239163650059054990221686005329323400623041393281236992 >>> (15*j.val))=true) i)
private theorem b79_16 (i : Fin 16) : fixed 79 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 79 (16+j.val) (1632016248609324611965184326150451907231189926486918405292794218218325008 >>> (15*j.val))=true) i)
private theorem b79_32 (i : Fin 16) : fixed 79 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 79 (32+j.val) (1686605084386309243600610950938510008327584633403459894302791939556245540 >>> (15*j.val))=true) i)
private theorem b79_48 (i : Fin 16) : fixed 79 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 79 (48+j.val) (1742690200494308996292478186799675564456937291230465360521307368576212998 >>> (15*j.val))=true) i)
theorem byMask79 (k : ℕ) (hk : k < 64) : fixed 79 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b79_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b79_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b79_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b79_48 ⟨k-48,by omega⟩
end Sun34.Cube
