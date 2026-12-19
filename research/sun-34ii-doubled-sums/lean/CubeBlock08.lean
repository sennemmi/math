import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b128_0 (i : Fin 1) : fixed 128 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 128 (0+j.val) (0 >>> (3*j.val))=true) i)
theorem byMask128 (k : ℕ) (hk : k < 1) : fixed 128 k := by
  simpa only [Nat.zero_add] using b128_0 ⟨k,by omega⟩
private theorem b129_0 (i : Fin 1) : fixed 129 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 129 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask129 (k : ℕ) (hk : k < 1) : fixed 129 k := by
  simpa only [Nat.zero_add] using b129_0 ⟨k,by omega⟩
private theorem b130_0 (i : Fin 1) : fixed 130 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 130 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask130 (k : ℕ) (hk : k < 1) : fixed 130 k := by
  simpa only [Nat.zero_add] using b130_0 ⟨k,by omega⟩
private theorem b131_0 (i : Fin 8) : fixed 131 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 131 (0+j.val) (4204427949716640633344 >>> (9*j.val))=true) i)
theorem byMask131 (k : ℕ) (hk : k < 8) : fixed 131 k := by
  simpa only [Nat.zero_add] using b131_0 ⟨k,by omega⟩
private theorem b132_0 (i : Fin 1) : fixed 132 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 132 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask132 (k : ℕ) (hk : k < 1) : fixed 132 k := by
  simpa only [Nat.zero_add] using b132_0 ⟨k,by omega⟩
private theorem b133_0 (i : Fin 8) : fixed 133 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 133 (0+j.val) (4203672576454814077440 >>> (9*j.val))=true) i)
theorem byMask133 (k : ℕ) (hk : k < 8) : fixed 133 k := by
  simpa only [Nat.zero_add] using b133_0 ⟨k,by omega⟩
private theorem b134_0 (i : Fin 8) : fixed 134 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 134 (0+j.val) (4203672576432294891520 >>> (9*j.val))=true) i)
theorem byMask134 (k : ℕ) (hk : k < 8) : fixed 134 k := by
  simpa only [Nat.zero_add] using b134_0 ⟨k,by omega⟩
private theorem b135_0 (i : Fin 8) : fixed 135 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 135 (0+j.val) (69474775727663847291228520448 >>> (12*j.val))=true) i)
theorem byMask135 (k : ℕ) (hk : k < 8) : fixed 135 k := by
  simpa only [Nat.zero_add] using b135_0 ⟨k,by omega⟩
private theorem b136_0 (i : Fin 1) : fixed 136 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 136 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask136 (k : ℕ) (hk : k < 1) : fixed 136 k := by
  simpa only [Nat.zero_add] using b136_0 ⟨k,by omega⟩
private theorem b137_0 (i : Fin 8) : fixed 137 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 137 (0+j.val) (4203671346903417127424 >>> (9*j.val))=true) i)
theorem byMask137 (k : ℕ) (hk : k < 8) : fixed 137 k := by
  simpa only [Nat.zero_add] using b137_0 ⟨k,by omega⟩
private theorem b138_0 (i : Fin 8) : fixed 138 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 138 (0+j.val) (4203671346925936345600 >>> (9*j.val))=true) i)
theorem byMask138 (k : ℕ) (hk : k < 8) : fixed 138 k := by
  simpa only [Nat.zero_add] using b138_0 ⟨k,by omega⟩
private theorem b139_0 (i : Fin 8) : fixed 139 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 139 (0+j.val) (69474778632458586790306025472 >>> (12*j.val))=true) i)
theorem byMask139 (k : ℕ) (hk : k < 8) : fixed 139 k := by
  simpa only [Nat.zero_add] using b139_0 ⟨k,by omega⟩
private theorem b140_0 (i : Fin 8) : fixed 140 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 140 (0+j.val) (4203671346925965677056 >>> (9*j.val))=true) i)
theorem byMask140 (k : ℕ) (hk : k < 8) : fixed 140 k := by
  simpa only [Nat.zero_add] using b140_0 ⟨k,by omega⟩
private theorem b141_0 (i : Fin 8) : fixed 141 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 141 (0+j.val) (69474580333418558909537325056 >>> (12*j.val))=true) i)
theorem byMask141 (k : ℕ) (hk : k < 8) : fixed 141 k := by
  simpa only [Nat.zero_add] using b141_0 ⟨k,by omega⟩
private theorem b142_0 (i : Fin 8) : fixed 142 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 142 (0+j.val) (69474580333418453579725803520 >>> (12*j.val))=true) i)
theorem byMask142 (k : ℕ) (hk : k < 8) : fixed 142 k := by
  simpa only [Nat.zero_add] using b142_0 ⟨k,by omega⟩
private theorem b143_0 (i : Fin 16) : fixed 143 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 143 (0+j.val) (245828247246182259403941388649471170236890740824362883959112797522264064 >>> (15*j.val))=true) i)
private theorem b143_16 (i : Fin 16) : fixed 143 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 143 (16+j.val) (1558035943283349518175204752899963880000433776285862920574646960068788354 >>> (15*j.val))=true) i)
private theorem b143_32 (i : Fin 16) : fixed 143 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 143 (32+j.val) (1566575704262925198491217461418766096514456028797895086207199924733476900 >>> (15*j.val))=true) i)
private theorem b143_48 (i : Fin 16) : fixed 143 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 143 (48+j.val) (1573592254583863018015829822453913885423237715300127965606678652775882800 >>> (15*j.val))=true) i)
theorem byMask143 (k : ℕ) (hk : k < 64) : fixed 143 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b143_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b143_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b143_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b143_48 ⟨k-48,by omega⟩
end Sun34.Cube
