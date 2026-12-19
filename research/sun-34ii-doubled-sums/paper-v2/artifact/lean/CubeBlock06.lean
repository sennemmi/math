import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b96_0 (i : Fin 1) : fixed 96 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 96 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask96 (k : ℕ) (hk : k < 1) : fixed 96 k := by
  simpa only [Nat.zero_add] using b96_0 ⟨k,by omega⟩
private theorem b97_0 (i : Fin 8) : fixed 97 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 97 (0+j.val) (4203661493380454027776 >>> (9*j.val))=true) i)
theorem byMask97 (k : ℕ) (hk : k < 8) : fixed 97 k := by
  simpa only [Nat.zero_add] using b97_0 ⟨k,by omega⟩
private theorem b98_0 (i : Fin 8) : fixed 98 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 98 (0+j.val) (4203671329611476140544 >>> (9*j.val))=true) i)
theorem byMask98 (k : ℕ) (hk : k < 8) : fixed 98 k := by
  simpa only [Nat.zero_add] using b98_0 ⟨k,by omega⟩
private theorem b99_0 (i : Fin 8) : fixed 99 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 99 (0+j.val) (70422378176563776405744386048 >>> (12*j.val))=true) i)
theorem byMask99 (k : ℕ) (hk : k < 8) : fixed 99 k := by
  simpa only [Nat.zero_add] using b99_0 ⟨k,by omega⟩
private theorem b100_0 (i : Fin 8) : fixed 100 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 100 (0+j.val) (582046817034166604288 >>> (9*j.val))=true) i)
theorem byMask100 (k : ℕ) (hk : k < 8) : fixed 100 k := by
  simpa only [Nat.zero_add] using b100_0 ⟨k,by omega⟩
private theorem b101_0 (i : Fin 8) : fixed 101 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 101 (0+j.val) (69474580333993788414974263296 >>> (12*j.val))=true) i)
theorem byMask101 (k : ℕ) (hk : k < 8) : fixed 101 k := by
  simpa only [Nat.zero_add] using b101_0 ⟨k,by omega⟩
private theorem b102_0 (i : Fin 8) : fixed 102 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 102 (0+j.val) (9765101628936687142670962688 >>> (12*j.val))=true) i)
theorem byMask102 (k : ℕ) (hk : k < 8) : fixed 102 k := by
  simpa only [Nat.zero_add] using b102_0 ⟨k,by omega⟩
private theorem b103_0 (i : Fin 16) : fixed 103 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 103 (0+j.val) (420580870725812341866830276902038364150719199093437217480477512667496448 >>> (15*j.val))=true) i)
private theorem b103_16 (i : Fin 16) : fixed 103 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 103 (16+j.val) (1654288274935093456615072413790493755176588612587985074825758275583386624 >>> (15*j.val))=true) i)
private theorem b103_32 (i : Fin 16) : fixed 103 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 103 (32+j.val) (1323887252016097797676398858999788661334780207887624632192547303982121216 >>> (15*j.val))=true) i)
private theorem b103_48 (i : Fin 16) : fixed 103 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 103 (48+j.val) (1766468665783355834469297089743763702711077246661111808484132397726862720 >>> (15*j.val))=true) i)
theorem byMask103 (k : ℕ) (hk : k < 64) : fixed 103 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b103_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b103_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b103_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b103_48 ⟨k-48,by omega⟩
private theorem b104_0 (i : Fin 8) : fixed 104 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 104 (0+j.val) (582056653265188717056 >>> (9*j.val))=true) i)
theorem byMask104 (k : ℕ) (hk : k < 8) : fixed 104 k := by
  simpa only [Nat.zero_add] using b104_0 ⟨k,by omega⟩
private theorem b105_0 (i : Fin 8) : fixed 105 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 105 (0+j.val) (77992265535544106094225031168 >>> (12*j.val))=true) i)
theorem byMask105 (k : ℕ) (hk : k < 8) : fixed 105 k := by
  simpa only [Nat.zero_add] using b105_0 ⟨k,by omega⟩
private theorem b106_0 (i : Fin 8) : fixed 106 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 106 (0+j.val) (9750818246465643698462920704 >>> (12*j.val))=true) i)
theorem byMask106 (k : ℕ) (hk : k < 8) : fixed 106 k := by
  simpa only [Nat.zero_add] using b106_0 ⟨k,by omega⟩
private theorem b107_0 (i : Fin 16) : fixed 107 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 107 (0+j.val) (1580074256986627058577196261532876779001353763738639280779433125848547328 >>> (15*j.val))=true) i)
private theorem b107_16 (i : Fin 16) : fixed 107 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 107 (16+j.val) (1654305932483489395470570505374145115012849693847372391695200422789129216 >>> (15*j.val))=true) i)
private theorem b107_32 (i : Fin 16) : fixed 107 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 107 (32+j.val) (1758697271863897136926567304365712107219883522409835131120532726169485568 >>> (15*j.val))=true) i)
private theorem b107_48 (i : Fin 16) : fixed 107 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 107 (48+j.val) (1766468666188304221622588216395622739120404958925778503554142588828421504 >>> (15*j.val))=true) i)
theorem byMask107 (k : ℕ) (hk : k < 64) : fixed 107 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b107_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b107_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b107_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b107_48 ⟨k-48,by omega⟩
private theorem b108_0 (i : Fin 8) : fixed 108 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 108 (0+j.val) (8803020403895655726720483328 >>> (12*j.val))=true) i)
theorem byMask108 (k : ℕ) (hk : k < 8) : fixed 108 k := by
  simpa only [Nat.zero_add] using b108_0 ⟨k,by omega⟩
private theorem b109_0 (i : Fin 16) : fixed 109 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 109 (0+j.val) (417218783129292879673064874797756223341143139147620954537555263076990976 >>> (15*j.val))=true) i)
private theorem b109_16 (i : Fin 16) : fixed 109 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 109 (16+j.val) (857513665570789645303565472052935086541750164092205895605032416923165696 >>> (15*j.val))=true) i)
private theorem b109_32 (i : Fin 16) : fixed 109 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 109 (32+j.val) (1741712505463591751449156810676666620325584030619441042202888635870644228 >>> (15*j.val))=true) i)
private theorem b109_48 (i : Fin 16) : fixed 109 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 109 (48+j.val) (1742683473723002567452184440503043211327336436181182721971730501054455814 >>> (15*j.val))=true) i)
theorem byMask109 (k : ℕ) (hk : k < 64) : fixed 109 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b109_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b109_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b109_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b109_48 ⟨k-48,by omega⟩
private theorem b110_0 (i : Fin 16) : fixed 110 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 110 (0+j.val) (1576712169390107595528991580285010021213467121766523024078415126511747072 >>> (15*j.val))=true) i)
private theorem b110_16 (i : Fin 16) : fixed 110 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 110 (16+j.val) (857531081222633786294079241793802459596195526784546056047425813301437440 >>> (15*j.val))=true) i)
private theorem b110_32 (i : Fin 16) : fixed 110 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 110 (32+j.val) (1686606374475936626471003857588033005212849595789781042123797299008145412 >>> (15*j.val))=true) i)
private theorem b110_48 (i : Fin 16) : fixed 110 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 110 (48+j.val) (1742683473671680983663688515793206386142545291992211992920465473748295686 >>> (15*j.val))=true) i)
theorem byMask110 (k : ℕ) (hk : k < 64) : fixed 110 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b110_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b110_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b110_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b110_48 ⟨k-48,by omega⟩
private theorem b111_0 (i : Fin 16) : fixed 111 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 111 (0+j.val) (123481312949961918068406299123493910928632658916723054876354529567275733236421002002432 >>> (18*j.val))=true) i)
private theorem b111_16 (i : Fin 16) : fixed 111 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 111 (16+j.val) (459365509164305542101629769997630440474589156028621697789581907718916439254989776429056 >>> (18*j.val))=true) i)
private theorem b111_32 (i : Fin 16) : fixed 111 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 111 (32+j.val) (370928544308006114483609478644061485222438096573103652872242873792904447135340749259008 >>> (18*j.val))=true) i)
private theorem b111_48 (i : Fin 16) : fixed 111 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 111 (48+j.val) (490510578681067642465718960776019887759238274498489738511650617215550571291416031423488 >>> (18*j.val))=true) i)
theorem byMask111 (k : ℕ) (hk : k < 64) : fixed 111 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b111_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b111_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b111_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b111_48 ⟨k-48,by omega⟩
end Sun34.Cube
