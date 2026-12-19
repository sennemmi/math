import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b160_0 (i : Fin 1) : fixed 160 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 1, check 160 (0+j.val) (0 >>> (6*j.val))=true) i)
theorem byMask160 (k : ℕ) (hk : k < 1) : fixed 160 k := by
  simpa only [Nat.zero_add] using b160_0 ⟨k,by omega⟩
private theorem b161_0 (i : Fin 8) : fixed 161 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 161 (0+j.val) (4203661493377639157760 >>> (9*j.val))=true) i)
theorem byMask161 (k : ℕ) (hk : k < 8) : fixed 161 k := by
  simpa only [Nat.zero_add] using b161_0 ⟨k,by omega⟩
private theorem b162_0 (i : Fin 8) : fixed 162 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 162 (0+j.val) (4203671329608661238272 >>> (9*j.val))=true) i)
theorem byMask162 (k : ℕ) (hk : k < 8) : fixed 162 k := by
  simpa only [Nat.zero_add] using b162_0 ⟨k,by omega⟩
private theorem b163_0 (i : Fin 8) : fixed 163 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 163 (0+j.val) (69474778673378291544573906944 >>> (12*j.val))=true) i)
theorem byMask163 (k : ℕ) (hk : k < 8) : fixed 163 k := by
  simpa only [Nat.zero_add] using b163_0 ⟨k,by omega⟩
private theorem b164_0 (i : Fin 8) : fixed 164 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 164 (0+j.val) (582056653239854600192 >>> (9*j.val))=true) i)
theorem byMask164 (k : ℕ) (hk : k < 8) : fixed 164 k := by
  simpa only [Nat.zero_add] using b164_0 ⟨k,by omega⟩
private theorem b165_0 (i : Fin 8) : fixed 165 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 165 (0+j.val) (9765101306181704704543723520 >>> (12*j.val))=true) i)
theorem byMask165 (k : ℕ) (hk : k < 8) : fixed 165 k := by
  simpa only [Nat.zero_add] using b165_0 ⟨k,by omega⟩
private theorem b166_0 (i : Fin 8) : fixed 166 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 166 (0+j.val) (69474577710585197887639289856 >>> (12*j.val))=true) i)
theorem byMask166 (k : ℕ) (hk : k < 8) : fixed 166 k := by
  simpa only [Nat.zero_add] using b166_0 ⟨k,by omega⟩
private theorem b167_0 (i : Fin 16) : fixed 167 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 167 (0+j.val) (417938795245193924604876667380671447785515353707048001085962680979685376 >>> (15*j.val))=true) i)
private theorem b167_16 (i : Fin 16) : fixed 167 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 167 (16+j.val) (880178058438521628152815933803631751649914772514623193918521272894039040 >>> (15*j.val))=true) i)
private theorem b167_32 (i : Fin 16) : fixed 167 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 167 (32+j.val) (1756803440922822105958821895501483148046743294925003556335203447948493056 >>> (15*j.val))=true) i)
private theorem b167_48 (i : Fin 16) : fixed 167 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 167 (48+j.val) (1763826510783423981050320105523866122844508499984079215301241881569299840 >>> (15*j.val))=true) i)
theorem byMask167 (k : ℕ) (hk : k < 64) : fixed 167 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b167_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b167_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b167_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b167_48 ⟨k-48,by omega⟩
private theorem b168_0 (i : Fin 8) : fixed 168 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 168 (0+j.val) (582046817008832483840 >>> (9*j.val))=true) i)
theorem byMask168 (k : ℕ) (hk : k < 8) : fixed 168 k := by
  simpa only [Nat.zero_add] using b168_0 ⟨k,by omega⟩
private theorem b169_0 (i : Fin 8) : fixed 169 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 169 (0+j.val) (9750820869874468047508475904 >>> (12*j.val))=true) i)
theorem byMask169 (k : ℕ) (hk : k < 8) : fixed 169 k := by
  simpa only [Nat.zero_add] using b169_0 ⟨k,by omega⟩
private theorem b170_0 (i : Fin 8) : fixed 170 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 170 (0+j.val) (77992265858299065446368018432 >>> (12*j.val))=true) i)
theorem byMask170 (k : ℕ) (hk : k < 8) : fixed 170 k := by
  simpa only [Nat.zero_add] using b170_0 ⟨k,by omega⟩
private theorem b171_0 (i : Fin 16) : fixed 171 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 171 (0+j.val) (1577432181506008640471606543199984935738007607190275535272295754270507008 >>> (15*j.val))=true) i)
private theorem b171_16 (i : Fin 16) : fixed 171 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 171 (16+j.val) (1653155611258112781018279634061188334689645330342724506638293421649077248 >>> (15*j.val))=true) i)
private theorem b171_32 (i : Fin 16) : fixed 171 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 171 (32+j.val) (1756802600069993314822534354312230861731307301878517428595162800682483968 >>> (15*j.val))=true) i)
private theorem b171_48 (i : Fin 16) : fixed 171 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 171 (48+j.val) (1763826510783442518786849219380954499280211906427419668286446575351532928 >>> (15*j.val))=true) i)
theorem byMask171 (k : ℕ) (hk : k < 64) : fixed 171 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b171_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b171_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b171_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b171_48 ⟨k-48,by omega⟩
private theorem b172_0 (i : Fin 8) : fixed 172 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 172 (0+j.val) (8803020444240038631602950144 >>> (12*j.val))=true) i)
theorem byMask172 (k : ℕ) (hk : k < 8) : fixed 172 k := by
  simpa only [Nat.zero_add] using b172_0 ⟨k,by omega⟩
private theorem b173_0 (i : Fin 16) : fixed 173 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 173 (0+j.val) (1576712170313873415559008374671823981516967082140495351269995860224671744 >>> (15*j.val))=true) i)
private theorem b173_16 (i : Fin 16) : fixed 173 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 173 (16+j.val) (1630509256402896622223144179894964182273570079410152318586778992369017856 >>> (15*j.val))=true) i)
private theorem b173_32 (i : Fin 16) : fixed 173 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 173 (32+j.val) (1741711203855432478049309430793884326089802768662070130797514001547134980 >>> (15*j.val))=true) i)
private theorem b173_48 (i : Fin 16) : fixed 173 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 173 (48+j.val) (1742683473723000218806987093160881021851406811050092397451903003533991942 >>> (15*j.val))=true) i)
theorem byMask173 (k : ℕ) (hk : k < 64) : fixed 173 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b173_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b173_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b173_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b173_48 ⟨k-48,by omega⟩
private theorem b174_0 (i : Fin 16) : fixed 174 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 174 (0+j.val) (417218784053058698836857110590107207708569705239386053429290159877128192 >>> (15*j.val))=true) i)
private theorem b174_16 (i : Fin 16) : fixed 174 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 174 (16+j.val) (857531116138178130216870271485108453450738877531915921494396315749327872 >>> (15*j.val))=true) i)
private theorem b174_32 (i : Fin 16) : fixed 174 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 174 (32+j.val) (1741704477032802148959009101279866031703124267082647442111097248244172804 >>> (15*j.val))=true) i)
private theorem b174_48 (i : Fin 16) : fixed 174 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 174 (48+j.val) (1742683473723002567452184440503043211327336435996870176611893877819269126 >>> (15*j.val))=true) i)
theorem byMask174 (k : ℕ) (hk : k < 64) : fixed 174 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b174_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b174_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b174_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b174_48 ⟨k-48,by omega⟩
private theorem b175_0 (i : Fin 16) : fixed 175 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 175 (0+j.val) (123481312950011389644680373882181384336651631428313163386099061454246618170893426229248 >>> (18*j.val))=true) i)
private theorem b175_16 (i : Fin 16) : fixed 175 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 175 (16+j.val) (58164455339479243344709356221423962819730550762612638448402555573369753513325613883392 >>> (18*j.val))=true) i)
private theorem b175_32 (i : Fin 16) : fixed 175 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 175 (32+j.val) (490170518678317872089020272559382049427955994295253142373608781687354949025817644107776 >>> (18*j.val))=true) i)
private theorem b175_48 (i : Fin 16) : fixed 175 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 175 (48+j.val) (490417618586276395811597034157205203643065511554404141138796053471186213024825058814976 >>> (18*j.val))=true) i)
theorem byMask175 (k : ℕ) (hk : k < 64) : fixed 175 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b175_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b175_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b175_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b175_48 ⟨k-48,by omega⟩
end Sun34.Cube
