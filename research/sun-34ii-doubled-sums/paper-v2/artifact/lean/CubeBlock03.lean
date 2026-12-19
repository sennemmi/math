import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b48_0 (i : Fin 1) : fixed 48 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 48 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask48 (k : ℕ) (hk : k < 1) : fixed 48 k := by
  simpa only [Nat.zero_add] using b48_0 ⟨k,by omega⟩
private theorem b49_0 (i : Fin 8) : fixed 49 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 49 (0+j.val) (4203671329608657571840 >>> (9*j.val))=true) i)
theorem byMask49 (k : ℕ) (hk : k < 8) : fixed 49 k := by
  simpa only [Nat.zero_add] using b49_0 ⟨k,by omega⟩
private theorem b50_0 (i : Fin 8) : fixed 50 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 50 (0+j.val) (582046817008799485952 >>> (9*j.val))=true) i)
theorem byMask50 (k : ℕ) (hk : k < 8) : fixed 50 k := by
  simpa only [Nat.zero_add] using b50_0 ⟨k,by omega⟩
private theorem b51_0 (i : Fin 8) : fixed 51 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 51 (0+j.val) (78006543389181083189111947264 >>> (12*j.val))=true) i)
theorem byMask51 (k : ℕ) (hk : k < 8) : fixed 51 k := by
  simpa only [Nat.zero_add] using b51_0 ⟨k,by omega⟩
private theorem b52_0 (i : Fin 8) : fixed 52 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 52 (0+j.val) (4197618507105456656384 >>> (9*j.val))=true) i)
theorem byMask52 (k : ℕ) (hk : k < 8) : fixed 52 k := by
  simpa only [Nat.zero_add] using b52_0 ⟨k,by omega⟩
private theorem b53_0 (i : Fin 8) : fixed 53 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 53 (0+j.val) (70409880212313919653356503040 >>> (12*j.val))=true) i)
theorem byMask53 (k : ℕ) (hk : k < 8) : fixed 53 k := by
  simpa only [Nat.zero_add] using b53_0 ⟨k,by omega⟩
private theorem b54_0 (i : Fin 8) : fixed 54 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 54 (0+j.val) (70409882794353698357418954752 >>> (12*j.val))=true) i)
theorem byMask54 (k : ℕ) (hk : k < 8) : fixed 54 k := by
  simpa only [Nat.zero_add] using b54_0 ⟨k,by omega⟩
private theorem b55_0 (i : Fin 16) : fixed 55 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 55 (0+j.val) (1580080534597761708319513940349805755542897626888815800862615014968655872 >>> (15*j.val))=true) i)
private theorem b55_16 (i : Fin 16) : fixed 55 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 55 (16+j.val) (881310376199602000579749649068386609492922696647901973879501316723876864 >>> (15*j.val))=true) i)
private theorem b55_32 (i : Fin 16) : fixed 55 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 55 (32+j.val) (1710385105014968553981348742216734784964362242497434987113843809233977376 >>> (15*j.val))=true) i)
private theorem b55_48 (i : Fin 16) : fixed 55 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 55 (48+j.val) (1766462031468934836610107720715910701274240444206263732460625483389209984 >>> (15*j.val))=true) i)
theorem byMask55 (k : ℕ) (hk : k < 64) : fixed 55 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b55_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b55_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b55_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b55_48 ⟨k-48,by omega⟩
private theorem b56_0 (i : Fin 8) : fixed 56 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 56 (0+j.val) (588099639540222824448 >>> (9*j.val))=true) i)
theorem byMask56 (k : ℕ) (hk : k < 8) : fixed 56 k := by
  simpa only [Nat.zero_add] using b56_0 ⟨k,by omega⟩
private theorem b57_0 (i : Fin 8) : fixed 57 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 57 (0+j.val) (9763512008436251317592166400 >>> (12*j.val))=true) i)
theorem byMask57 (k : ℕ) (hk : k < 8) : fixed 57 k := by
  simpa only [Nat.zero_add] using b57_0 ⟨k,by omega⟩
private theorem b58_0 (i : Fin 8) : fixed 58 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 58 (0+j.val) (9763514590475914591728828416 >>> (12*j.val))=true) i)
theorem byMask58 (k : ℕ) (hk : k < 8) : fixed 58 k := by
  simpa only [Nat.zero_add] using b58_0 ⟨k,by omega⟩
private theorem b59_0 (i : Fin 16) : fixed 59 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 59 (0+j.val) (417974491172744148444131877366937757481035508381136095728970784284082176 >>> (15*j.val))=true) i)
private theorem b59_16 (i : Fin 16) : fixed 59 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 59 (16+j.val) (1653155922618422840723436034277093066246507021280641811609617068644934656 >>> (15*j.val))=true) i)
private theorem b59_32 (i : Fin 16) : fixed 59 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 59 (32+j.val) (1322000055735336931191400191501994476060006143415775088131059219943524356 >>> (15*j.val))=true) i)
private theorem b59_48 (i : Fin 16) : fixed 59 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 59 (48+j.val) (1763819875704119012530796123893351391470090700906041478731010377982894464 >>> (15*j.val))=true) i)
theorem byMask59 (k : ℕ) (hk : k < 64) : fixed 59 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b59_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b59_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b59_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b59_48 ⟨k-48,by omega⟩
private theorem b60_0 (i : Fin 8) : fixed 60 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 60 (0+j.val) (9763514913861376427688198144 >>> (12*j.val))=true) i)
theorem byMask60 (k : ℕ) (hk : k < 8) : fixed 60 k := by
  simpa only [Nat.zero_add] using b60_0 ⟨k,by omega⟩
private theorem b61_0 (i : Fin 16) : fixed 61 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 61 (0+j.val) (1598198078793883801731304508550300548717223471556391946653031361327136768 >>> (15*j.val))=true) i)
private theorem b61_16 (i : Fin 16) : fixed 61 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 61 (16+j.val) (881292684017549109960188837075814637523044080040554920486081603351879808 >>> (15*j.val))=true) i)
private theorem b61_32 (i : Fin 16) : fixed 61 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 61 (32+j.val) (1704345247641290972209276363290131814327093928895851437730057057984594176 >>> (15*j.val))=true) i)
private theorem b61_48 (i : Fin 16) : fixed 61 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 61 (48+j.val) (1766469495471963767920469314537361275403740233963351302199074335014281600 >>> (15*j.val))=true) i)
theorem byMask61 (k : ℕ) (hk : k < 64) : fixed 61 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b61_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b61_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b61_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b61_48 ⟨k-48,by omega⟩
private theorem b62_0 (i : Fin 16) : fixed 62 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 62 (0+j.val) (420616635781777943911740786335514721729325406266401032945220661077344256 >>> (15*j.val))=true) i)
private theorem b62_16 (i : Fin 16) : fixed 62 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 62 (16+j.val) (1642227633865955750763153443908462187655440418568595778323512267056350224 >>> (15*j.val))=true) i)
private theorem b62_32 (i : Fin 16) : fixed 62 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 62 (32+j.val) (1323880674920321862202455221117240011635994007244099690302039383149119520 >>> (15*j.val))=true) i)
private theorem b62_48 (i : Fin 16) : fixed 62 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 62 (48+j.val) (1766469495117650664672684944635904283315740444553473162540921279923883056 >>> (15*j.val))=true) i)
theorem byMask62 (k : ℕ) (hk : k < 64) : fixed 62 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b62_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b62_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b62_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b62_48 ⟨k-48,by omega⟩
private theorem b63_0 (i : Fin 16) : fixed 63 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 63 (0+j.val) (449849703051214921192150475775860359393232851773935887468211289468615036572398837039104 >>> (18*j.val))=true) i)
private theorem b63_16 (i : Fin 16) : fixed 63 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 63 (16+j.val) (217458324492818411548192202323092759927805155101373095768893320653699974482849511317504 >>> (18*j.val))=true) i)
private theorem b63_32 (i : Fin 16) : fixed 63 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 63 (32+j.val) (495017938653332274121421298598796293954795624370164031494087257878590484549921480378624 >>> (18*j.val))=true) i)
private theorem b63_48 (i : Fin 16) : fixed 63 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 63 (48+j.val) (497203712117132491685761066561499652339699955292489155632637273682449249791338166291456 >>> (18*j.val))=true) i)
theorem byMask63 (k : ℕ) (hk : k < 64) : fixed 63 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b63_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b63_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b63_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b63_48 ⟨k-48,by omega⟩
end Sun34.Cube
