import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b144_0 (i : Fin 1) : fixed 144 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 144 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask144 (k : ℕ) (hk : k < 1) : fixed 144 k := by
  simpa only [Nat.zero_add] using b144_0 ⟨k,by omega⟩
private theorem b145_0 (i : Fin 8) : fixed 145 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 145 (0+j.val) (4203671329611476140544 >>> (9*j.val))=true) i)
theorem byMask145 (k : ℕ) (hk : k < 8) : fixed 145 k := by
  simpa only [Nat.zero_add] using b145_0 ⟨k,by omega⟩
private theorem b146_0 (i : Fin 8) : fixed 146 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 146 (0+j.val) (4203661493380454027776 >>> (9*j.val))=true) i)
theorem byMask146 (k : ℕ) (hk : k < 8) : fixed 146 k := by
  simpa only [Nat.zero_add] using b146_0 ⟨k,by omega⟩
private theorem b147_0 (i : Fin 8) : fixed 147 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 147 (0+j.val) (69474778633033816295747092480 >>> (12*j.val))=true) i)
theorem byMask147 (k : ℕ) (hk : k < 8) : fixed 147 k := by
  simpa only [Nat.zero_add] using b147_0 ⟨k,by omega⟩
private theorem b148_0 (i : Fin 8) : fixed 148 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 148 (0+j.val) (582056653265188717056 >>> (9*j.val))=true) i)
theorem byMask148 (k : ℕ) (hk : k < 8) : fixed 148 k := by
  simpa only [Nat.zero_add] using b148_0 ⟨k,by omega⟩
private theorem b149_0 (i : Fin 8) : fixed 149 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 149 (0+j.val) (9750818246465643698462920704 >>> (12*j.val))=true) i)
theorem byMask149 (k : ℕ) (hk : k < 8) : fixed 149 k := by
  simpa only [Nat.zero_add] using b149_0 ⟨k,by omega⟩
private theorem b150_0 (i : Fin 8) : fixed 150 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 150 (0+j.val) (77992265535544106094225031168 >>> (12*j.val))=true) i)
theorem byMask150 (k : ℕ) (hk : k < 8) : fixed 150 k := by
  simpa only [Nat.zero_add] using b150_0 ⟨k,by omega⟩
private theorem b151_0 (i : Fin 16) : fixed 151 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 151 (0+j.val) (1577432182213246252967443729827993123278182228560569591058657641544810496 >>> (15*j.val))=true) i)
private theorem b151_16 (i : Fin 16) : fixed 151 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 151 (16+j.val) (1653173649280119293254642079307586331262036270740365013912444995251545088 >>> (15*j.val))=true) i)
private theorem b151_32 (i : Fin 16) : fixed 151 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 151 (32+j.val) (1756810133191613633232698508187923223127649965266667794120153248829686016 >>> (15*j.val))=true) i)
private theorem b151_48 (i : Fin 16) : fixed 151 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 151 (48+j.val) (1763826510783442518786849219380954499280211906600361111014146882914258304 >>> (15*j.val))=true) i)
theorem byMask151 (k : ℕ) (hk : k < 64) : fixed 151 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b151_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b151_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b151_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b151_48 ⟨k-48,by omega⟩
private theorem b152_0 (i : Fin 8) : fixed 152 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 152 (0+j.val) (582046817034166604288 >>> (9*j.val))=true) i)
theorem byMask152 (k : ℕ) (hk : k < 8) : fixed 152 k := by
  simpa only [Nat.zero_add] using b152_0 ⟨k,by omega⟩
private theorem b153_0 (i : Fin 8) : fixed 153 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 153 (0+j.val) (9765101628936687142670962688 >>> (12*j.val))=true) i)
theorem byMask153 (k : ℕ) (hk : k < 8) : fixed 153 k := by
  simpa only [Nat.zero_add] using b153_0 ⟨k,by omega⟩
private theorem b154_0 (i : Fin 8) : fixed 154 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 154 (0+j.val) (69474580333993788414974263296 >>> (12*j.val))=true) i)
theorem byMask154 (k : ℕ) (hk : k < 8) : fixed 154 k := by
  simpa only [Nat.zero_add] using b154_0 ⟨k,by omega⟩
private theorem b155_0 (i : Fin 16) : fixed 155 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 155 (0+j.val) (417938795952431536256095636078336039549953122523785757863425151053332480 >>> (15*j.val))=true) i)
private theorem b155_16 (i : Fin 16) : fixed 155 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 155 (16+j.val) (1653155922618422840723436034277093066246507038611794081322694830857692160 >>> (15*j.val))=true) i)
private theorem b155_32 (i : Fin 16) : fixed 155 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 155 (32+j.val) (1322000113343814293980565874556563986312515087516459663834335784646885632 >>> (15*j.val))=true) i)
private theorem b155_48 (i : Fin 16) : fixed 155 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 155 (48+j.val) (1763826510378494131633558092729095462870884194335694432083560072810368384 >>> (15*j.val))=true) i)
theorem byMask155 (k : ℕ) (hk : k < 64) : fixed 155 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b155_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b155_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b155_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b155_48 ⟨k-48,by omega⟩
private theorem b156_0 (i : Fin 8) : fixed 156 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 156 (0+j.val) (9750619947425615836717776896 >>> (12*j.val))=true) i)
theorem byMask156 (k : ℕ) (hk : k < 8) : fixed 156 k := by
  simpa only [Nat.zero_add] using b156_0 ⟨k,by omega⟩
private theorem b157_0 (i : Fin 16) : fixed 157 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 157 (0+j.val) (1597848767577154040414868706874628618019595734323734701014834019425058816 >>> (15*j.val))=true) i)
private theorem b157_16 (i : Fin 16) : fixed 157 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 157 (16+j.val) (866589899755998713427170277901007971036848118594074004071933371106993152 >>> (15*j.val))=true) i)
private theorem b157_32 (i : Fin 16) : fixed 157 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 157 (32+j.val) (1701703483854204656037667733133830405390970558759100788989489453690030084 >>> (15*j.val))=true) i)
private theorem b157_48 (i : Fin 16) : fixed 157 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 157 (48+j.val) (1763820716910574606349600491910552304864089710595551004125044073080250374 >>> (15*j.val))=true) i)
theorem byMask157 (k : ℕ) (hk : k < 64) : fixed 157 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b157_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b157_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b157_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b157_48 ⟨k-48,by omega⟩
private theorem b158_0 (i : Fin 16) : fixed 158 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 158 (0+j.val) (438355381316339324551085128436825469126515420572178472303759137506885632 >>> (15*j.val))=true) i)
private theorem b158_16 (i : Fin 16) : fixed 158 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 158 (16+j.val) (866571931197750463030992880585405356548257548948264917867075837223838720 >>> (15*j.val))=true) i)
private theorem b158_32 (i : Fin 16) : fixed 158 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 158 (32+j.val) (1756809614841859781000107180098977693063452487764779738205924454589040644 >>> (15*j.val))=true) i)
private theorem b158_48 (i : Fin 16) : fixed 158 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 158 (48+j.val) (1763820716961896190138096416620389130048880854784521862291696148367761414 >>> (15*j.val))=true) i)
theorem byMask158 (k : ℕ) (hk : k < 64) : fixed 158 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b158_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b158_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b158_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b158_48 ⟨k-48,by omega⟩
private theorem b159_0 (i : Fin 16) : fixed 159 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 159 (0+j.val) (118381823318811344057784145676707548423022413200379653692635540906987854633190872317952 >>> (18*j.val))=true) i)
private theorem b159_16 (i : Fin 16) : fixed 159 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 159 (16+j.val) (465275082878817560944229056740319876595275961851137820762917097033886816023780169687040 >>> (18*j.val))=true) i)
private theorem b159_32 (i : Fin 16) : fixed 159 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 159 (32+j.val) (372628376093228967132286882515530642517968021304962927454201580133365576622653466347520 >>> (18*j.val))=true) i)
private theorem b159_48 (i : Fin 16) : fixed 159 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 159 (48+j.val) (496367022613936263392941994939278190091815937911683870276349069290597157595451729404288 >>> (18*j.val))=true) i)
theorem byMask159 (k : ℕ) (hk : k < 64) : fixed 159 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b159_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b159_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b159_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b159_48 ⟨k-48,by omega⟩
end Sun34.Cube
