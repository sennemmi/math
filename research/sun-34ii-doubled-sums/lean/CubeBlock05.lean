import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b80_0 (i : Fin 1) : fixed 80 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 80 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask80 (k : ℕ) (hk : k < 1) : fixed 80 k := by
  simpa only [Nat.zero_add] using b80_0 ⟨k,by omega⟩
private theorem b81_0 (i : Fin 8) : fixed 81 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 81 (0+j.val) (4203671329608661238272 >>> (9*j.val))=true) i)
theorem byMask81 (k : ℕ) (hk : k < 8) : fixed 81 k := by
  simpa only [Nat.zero_add] using b81_0 ⟨k,by omega⟩
private theorem b82_0 (i : Fin 8) : fixed 82 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 82 (0+j.val) (4203661493377639157760 >>> (9*j.val))=true) i)
theorem byMask82 (k : ℕ) (hk : k < 8) : fixed 82 k := by
  simpa only [Nat.zero_add] using b82_0 ⟨k,by omega⟩
private theorem b83_0 (i : Fin 8) : fixed 83 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 83 (0+j.val) (70422378136219510373661839360 >>> (12*j.val))=true) i)
theorem byMask83 (k : ℕ) (hk : k < 8) : fixed 83 k := by
  simpa only [Nat.zero_add] using b83_0 ⟨k,by omega⟩
private theorem b84_0 (i : Fin 8) : fixed 84 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 84 (0+j.val) (582046817008832483840 >>> (9*j.val))=true) i)
theorem byMask84 (k : ℕ) (hk : k < 8) : fixed 84 k := by
  simpa only [Nat.zero_add] using b84_0 ⟨k,by omega⟩
private theorem b85_0 (i : Fin 8) : fixed 85 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 85 (0+j.val) (77992265858299065446368018432 >>> (12*j.val))=true) i)
theorem byMask85 (k : ℕ) (hk : k < 8) : fixed 85 k := by
  simpa only [Nat.zero_add] using b85_0 ⟨k,by omega⟩
private theorem b86_0 (i : Fin 8) : fixed 86 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 86 (0+j.val) (9750820869874468047508475904 >>> (12*j.val))=true) i)
theorem byMask86 (k : ℕ) (hk : k < 8) : fixed 86 k := by
  simpa only [Nat.zero_add] using b86_0 ⟨k,by omega⟩
private theorem b87_0 (i : Fin 16) : fixed 87 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 87 (0+j.val) (1580074256281146991658374310392673247343555070147778513089102624407420928 >>> (15*j.val))=true) i)
private theorem b87_16 (i : Fin 16) : fixed 87 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 87 (16+j.val) (1654287998130379111382711684890163865832516699009590741588068523516929024 >>> (15*j.val))=true) i)
private theorem b87_32 (i : Fin 16) : fixed 87 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 87 (32+j.val) (1758689865449642909223049165880290496517240003737042168070428405696610560 >>> (15*j.val))=true) i)
private theorem b87_48 (i : Fin 16) : fixed 87 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 87 (48+j.val) (1766468666188304221622588216395622739120404958755745957877601215550098816 >>> (15*j.val))=true) i)
theorem byMask87 (k : ℕ) (hk : k < 64) : fixed 87 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b87_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b87_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b87_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b87_48 ⟨k-48,by omega⟩
private theorem b88_0 (i : Fin 8) : fixed 88 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 88 (0+j.val) (582056653239854600192 >>> (9*j.val))=true) i)
theorem byMask88 (k : ℕ) (hk : k < 8) : fixed 88 k := by
  simpa only [Nat.zero_add] using b88_0 ⟨k,by omega⟩
private theorem b89_0 (i : Fin 8) : fixed 89 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 89 (0+j.val) (69474577710585197887639289856 >>> (12*j.val))=true) i)
theorem byMask89 (k : ℕ) (hk : k < 8) : fixed 89 k := by
  simpa only [Nat.zero_add] using b89_0 ⟨k,by omega⟩
private theorem b90_0 (i : Fin 8) : fixed 90 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 90 (0+j.val) (9765101306181704704543723520 >>> (12*j.val))=true) i)
theorem byMask90 (k : ℕ) (hk : k < 8) : fixed 90 k := by
  simpa only [Nat.zero_add] using b90_0 ⟨k,by omega⟩
private theorem b91_0 (i : Fin 16) : fixed 91 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 91 (0+j.val) (420580870020332275790662325454541090513468275272969209006492673806172160 >>> (15*j.val))=true) i)
private theorem b91_16 (i : Fin 16) : fixed 91 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 91 (16+j.val) (881310341644000772187021568239507309596350796561340793583803686745285632 >>> (15*j.val))=true) i)
private theorem b91_32 (i : Fin 16) : fixed 91 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 91 (32+j.val) (1758690694783939799110894411984758504931222461904377236373686005354774784 >>> (15*j.val))=true) i)
private theorem b91_48 (i : Fin 16) : fixed 91 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 91 (48+j.val) (1766468666188285683886059102538534362684701552312141052367139236259073408 >>> (15*j.val))=true) i)
theorem byMask91 (k : ℕ) (hk : k < 64) : fixed 91 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b91_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b91_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b91_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b91_48 ⟨k-48,by omega⟩
private theorem b92_0 (i : Fin 8) : fixed 92 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 92 (0+j.val) (9750619907081257460690882560 >>> (12*j.val))=true) i)
theorem byMask92 (k : ℕ) (hk : k < 8) : fixed 92 k := by
  simpa only [Nat.zero_add] using b92_0 ⟨k,by omega⟩
private theorem b93_0 (i : Fin 16) : fixed 93 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 93 (0+j.val) (438355382254165508330999248131613700552949408899409875963745120972439552 >>> (15*j.val))=true) i)
private theorem b93_16 (i : Fin 16) : fixed 93 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 93 (16+j.val) (866590211116308773132326678116912702593709826866845801092597130692142080 >>> (15*j.val))=true) i)
private theorem b93_32 (i : Fin 16) : fixed 93 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 93 (32+j.val) (1756802600069998904163127593824343109990585881950845357913222088357185540 >>> (15*j.val))=true) i)
private theorem b93_48 (i : Fin 16) : fixed 93 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 93 (48+j.val) (1763820716961896190138096416620389130048880854623480493341130999407796230 >>> (15*j.val))=true) i)
theorem byMask93 (k : ℕ) (hk : k < 64) : fixed 93 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b93_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b93_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b93_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b93_48 ⟨k-48,by omega⟩
private theorem b94_0 (i : Fin 16) : fixed 94 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 94 (0+j.val) (1597848768514980225045293639262781123340590454667865014634235802836566016 >>> (15*j.val))=true) i)
private theorem b94_16 (i : Fin 16) : fixed 94 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 94 (16+j.val) (1639567522046729774496789255381968645845058271783893115909038303178990592 >>> (15*j.val))=true) i)
private theorem b94_32 (i : Fin 16) : fixed 94 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 94 (32+j.val) (1756809234744374023265889562660087181165636104497059571105374460797388804 >>> (15*j.val))=true) i)
private theorem b94_48 (i : Fin 16) : fixed 94 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 94 (48+j.val) (1763820716961893841492899069278226940572951229674587093979081841052180486 >>> (15*j.val))=true) i)
theorem byMask94 (k : ℕ) (hk : k < 64) : fixed 94 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b94_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b94_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b94_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b94_48 ⟨k-48,by omega⟩
private theorem b95_0 (i : Fin 16) : fixed 95 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 95 (0+j.val) (118381823318761872481510070918020075015003440688789545182891009020016969698718448091136 >>> (18*j.val))=true) i)
private theorem b95_16 (i : Fin 16) : fixed 95 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 95 (16+j.val) (61603965942268049910069190995414449270145173787493058188269162217198554766686499708928 >>> (18*j.val))=true) i)
private theorem b95_32 (i : Fin 16) : fixed 95 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 95 (32+j.val) (494486503453598208092629282229025858883597563444081964723634807143343658995128377409792 >>> (18*j.val))=true) i)
private theorem b95_48 (i : Fin 16) : fixed 95 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 95 (48+j.val) (496459982712235923500409875612934328199046373099777081912411944108334721857271814447488 >>> (18*j.val))=true) i)
theorem byMask95 (k : ℕ) (hk : k < 64) : fixed 95 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b95_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b95_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b95_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b95_48 ⟨k-48,by omega⟩
end Sun34.Cube
