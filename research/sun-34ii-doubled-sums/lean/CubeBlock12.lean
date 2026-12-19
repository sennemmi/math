import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b192_0 (i : Fin 1) : fixed 192 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 192 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask192 (k : ℕ) (hk : k < 1) : fixed 192 k := by
  simpa only [Nat.zero_add] using b192_0 ⟨k,by omega⟩
private theorem b193_0 (i : Fin 8) : fixed 193 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 193 (0+j.val) (4197618507105456656384 >>> (9*j.val))=true) i)
theorem byMask193 (k : ℕ) (hk : k < 8) : fixed 193 k := by
  simpa only [Nat.zero_add] using b193_0 ⟨k,by omega⟩
private theorem b194_0 (i : Fin 8) : fixed 194 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 194 (0+j.val) (588099639540222824448 >>> (9*j.val))=true) i)
theorem byMask194 (k : ℕ) (hk : k < 8) : fixed 194 k := by
  simpa only [Nat.zero_add] using b194_0 ⟨k,by omega⟩
private theorem b195_0 (i : Fin 8) : fixed 195 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 195 (0+j.val) (9763514913861376427688198144 >>> (12*j.val))=true) i)
theorem byMask195 (k : ℕ) (hk : k < 8) : fixed 195 k := by
  simpa only [Nat.zero_add] using b195_0 ⟨k,by omega⟩
private theorem b196_0 (i : Fin 8) : fixed 196 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 196 (0+j.val) (4203671329608657571840 >>> (9*j.val))=true) i)
theorem byMask196 (k : ℕ) (hk : k < 8) : fixed 196 k := by
  simpa only [Nat.zero_add] using b196_0 ⟨k,by omega⟩
private theorem b197_0 (i : Fin 8) : fixed 197 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 197 (0+j.val) (69461883989983634451591331840 >>> (12*j.val))=true) i)
theorem byMask197 (k : ℕ) (hk : k < 8) : fixed 197 k := by
  simpa only [Nat.zero_add] using b197_0 ⟨k,by omega⟩
private theorem b198_0 (i : Fin 8) : fixed 198 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 198 (0+j.val) (8815515786105967558701125632 >>> (12*j.val))=true) i)
theorem byMask198 (k : ℕ) (hk : k < 8) : fixed 198 k := by
  simpa only [Nat.zero_add] using b198_0 ⟨k,by omega⟩
private theorem b199_0 (i : Fin 16) : fixed 199 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 199 (0+j.val) (1576683476931021850406968702422733199152157749195103826104376637532405760 >>> (15*j.val))=true) i)
private theorem b199_16 (i : Fin 16) : fixed 199 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 199 (16+j.val) (859023180619731348844580238684153046360676801392101733032389671272357904 >>> (15*j.val))=true) i)
private theorem b199_32 (i : Fin 16) : fixed 199 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 199 (32+j.val) (1686605072883596025186585046663250853062970025892717419781066306991734816 >>> (15*j.val))=true) i)
private theorem b199_48 (i : Fin 16) : fixed 199 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 199 (48+j.val) (1742690200494292486047553237050961664137865163426821020868528800402038832 >>> (15*j.val))=true) i)
theorem byMask199 (k : ℕ) (hk : k < 64) : fixed 199 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b199_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b199_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b199_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b199_48 ⟨k-48,by omega⟩
private theorem b200_0 (i : Fin 8) : fixed 200 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 200 (0+j.val) (582046817008799485952 >>> (9*j.val))=true) i)
theorem byMask200 (k : ℕ) (hk : k < 8) : fixed 200 k := by
  simpa only [Nat.zero_add] using b200_0 ⟨k,by omega⟩
private theorem b201_0 (i : Fin 8) : fixed 201 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 201 (0+j.val) (69461886572023414598527913984 >>> (12*j.val))=true) i)
theorem byMask201 (k : ℕ) (hk : k < 8) : fixed 201 k := by
  simpa only [Nat.zero_add] using b201_0 ⟨k,by omega⟩
private theorem b202_0 (i : Fin 8) : fixed 202 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 202 (0+j.val) (8815518368145629389963657216 >>> (12*j.val))=true) i)
theorem byMask202 (k : ℕ) (hk : k < 8) : fixed 202 k := by
  simpa only [Nat.zero_add] using b202_0 ⟨k,by omega⟩
private theorem b203_0 (i : Fin 16) : fixed 203 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 203 (0+j.val) (414954885717659833275497136570388569098296170804099234096208670739136512 >>> (15*j.val))=true) i)
private theorem b203_16 (i : Fin 16) : fixed 203 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 203 (16+j.val) (1630526671455752289517167032484240863513283674314498690943990377751053314 >>> (15*j.val))=true) i)
private theorem b203_32 (i : Fin 16) : fixed 203 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 203 (32+j.val) (1300856269998445500815980486899765511958964420361252141802331712497518596 >>> (15*j.val))=true) i)
private theorem b203_48 (i : Fin 16) : fixed 203 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 203 (48+j.val) (1742690200135057909771547390751455906565031534923349493150512093749251078 >>> (15*j.val))=true) i)
theorem byMask203 (k : ℕ) (hk : k < 64) : fixed 203 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b203_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b203_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b203_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b203_48 ⟨k-48,by omega⟩
private theorem b204_0 (i : Fin 8) : fixed 204 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 204 (0+j.val) (78006543389181083189111947264 >>> (12*j.val))=true) i)
theorem byMask204 (k : ℕ) (hk : k < 8) : fixed 204 k := by
  simpa only [Nat.zero_add] using b204_0 ⟨k,by omega⟩
private theorem b205_0 (i : Fin 16) : fixed 205 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 205 (0+j.val) (1597820628741903557583590064456807074680087327051153361503404766347132928 >>> (15*j.val))=true) i)
private theorem b205_16 (i : Fin 16) : fixed 205 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 205 (16+j.val) (866589899755998713427170277901007971036848257243350010765970621962920960 >>> (15*j.val))=true) i)
private theorem b205_32 (i : Fin 16) : fixed 205 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 205 (32+j.val) (1701703944611305224280429888372592483422873646446124614134459386736951552 >>> (15*j.val))=true) i)
private theorem b205_48 (i : Fin 16) : fixed 205 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 205 (48+j.val) (1763819876057745815213312950721300018037253457761014694860515280330722310 >>> (15*j.val))=true) i)
theorem byMask205 (k : ℕ) (hk : k < 64) : fixed 205 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b205_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b205_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b205_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b205_48 ⟨k-48,by omega⟩
private theorem b206_0 (i : Fin 16) : fixed 206 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 206 (0+j.val) (417219578115038085569684309137942674295228917047014382480172153191792640 >>> (15*j.val))=true) i)
private theorem b206_16 (i : Fin 16) : fixed 206 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 206 (16+j.val) (1630508979958125242329402006515909605279861321406505420012723283517776896 >>> (15*j.val))=true) i)
private theorem b206_32 (i : Fin 16) : fixed 206 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 206 (32+j.val) (1300108118316153244288739408457494817104277417409423206805058197061109792 >>> (15*j.val))=true) i)
private theorem b206_48 (i : Fin 16) : fixed 206 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 206 (48+j.val) (1742682632458898071283828374796063029351751620255616029910443040123183110 >>> (15*j.val))=true) i)
theorem byMask206 (k : ℕ) (hk : k < 64) : fixed 206 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b206_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b206_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b206_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b206_48 ⟨k-48,by omega⟩
private theorem b207_0 (i : Fin 16) : fixed 207 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 207 (0+j.val) (443037059624579936856997055775648535146900791491345444074762683799570115537816170528768 >>> (18*j.val))=true) i)
private theorem b207_16 (i : Fin 16) : fixed 207 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 207 (16+j.val) (209928560777593718819679867928934474146975943261813918247983904448013383150597711405056 >>> (18*j.val))=true) i)
private theorem b207_32 (i : Fin 16) : fixed 207 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 207 (32+j.val) (489639533068580791683201048051695284150725057042864172759016169500223843845638213074980 >>> (18*j.val))=true) i)
private theorem b207_48 (i : Fin 16) : fixed 207 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 207 (48+j.val) (489673948401796487220623802960765325421269829928735932458550375858459187333392947937328 >>> (18*j.val))=true) i)
theorem byMask207 (k : ℕ) (hk : k < 64) : fixed 207 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b207_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b207_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b207_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b207_48 ⟨k-48,by omega⟩
end Sun34.Cube
