import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b176_0 (i : Fin 8) : fixed 176 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 176 (0+j.val) (4203671345001823998464 >>> (9*j.val))=true) i)
theorem byMask176 (k : ℕ) (hk : k < 8) : fixed 176 k := by
  simpa only [Nat.zero_add] using b176_0 ⟨k,by omega⟩
private theorem b177_0 (i : Fin 8) : fixed 177 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 177 (0+j.val) (69474577711160427393079840768 >>> (12*j.val))=true) i)
theorem byMask177 (k : ℕ) (hk : k < 8) : fixed 177 k := by
  simpa only [Nat.zero_add] using b177_0 ⟨k,by omega⟩
private theorem b178_0 (i : Fin 8) : fixed 178 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 178 (0+j.val) (69474577388279449491439882240 >>> (12*j.val))=true) i)
theorem byMask178 (k : ℕ) (hk : k < 8) : fixed 178 k := by
  simpa only [Nat.zero_add] using b178_0 ⟨k,by omega⟩
private theorem b179_0 (i : Fin 16) : fixed 179 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 179 (0+j.val) (245828246243654077234168013126008789815429473976992262370698381626736640 >>> (15*j.val))=true) i)
private theorem b179_16 (i : Fin 16) : fixed 179 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 179 (16+j.val) (1559565881170275106558928656635757253514058300478152712560650143490703378 >>> (15*j.val))=true) i)
private theorem b179_32 (i : Fin 16) : fixed 179 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 179 (32+j.val) (1565814098033701015834378752695244759722285702461766349365128779753619716 >>> (15*j.val))=true) i)
private theorem b179_48 (i : Fin 16) : fixed 179 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 179 (48+j.val) (1573592254583141188097492013357292769074576818090585665822235862341574704 >>> (15*j.val))=true) i)
theorem byMask179 (k : ℕ) (hk : k < 64) : fixed 179 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b179_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b179_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b179_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b179_48 ⟨k-48,by omega⟩
private theorem b180_0 (i : Fin 8) : fixed 180 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 180 (0+j.val) (8801235389709513905714237440 >>> (12*j.val))=true) i)
theorem byMask180 (k : ℕ) (hk : k < 8) : fixed 180 k := by
  simpa only [Nat.zero_add] using b180_0 ⟨k,by omega⟩
private theorem b181_0 (i : Fin 16) : fixed 181 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 181 (0+j.val) (414954977146023405320328784357325676815904390548892661757546415576580096 >>> (15*j.val))=true) i)
private theorem b181_16 (i : Fin 16) : fixed 181 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 181 (16+j.val) (1630524495420599656708329492040981454205763591359429245349905935498510354 >>> (15*j.val))=true) i)
private theorem b181_32 (i : Fin 16) : fixed 181 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 181 (32+j.val) (1245756024966523805195127771220564264120147707457913511254295747857760288 >>> (15*j.val))=true) i)
private theorem b181_48 (i : Fin 16) : fixed 181 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 181 (48+j.val) (1742683473261105964710319201128650172100901406357427143244989384794267654 >>> (15*j.val))=true) i)
theorem byMask181 (k : ℕ) (hk : k < 64) : fixed 181 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b181_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b181_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b181_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b181_48 ⟨k-48,by omega⟩
private theorem b182_0 (i : Fin 16) : fixed 182 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 182 (0+j.val) (417219613390525426832789137891532724507682605653267539192183858384633856 >>> (15*j.val))=true) i)
private theorem b182_16 (i : Fin 16) : fixed 182 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 182 (16+j.val) (1632034252366470754351960167076983930321826017234891059934723087421177874 >>> (15*j.val))=true) i)
private theorem b182_32 (i : Fin 16) : fixed 182 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 182 (32+j.val) (1245745612101205689011531963517581245883038462835500293784755384674041888 >>> (15*j.val))=true) i)
private theorem b182_48 (i : Fin 16) : fixed 182 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 182 (48+j.val) (1742683473261087170186315527336569112352237901516239724282087143347806214 >>> (15*j.val))=true) i)
theorem byMask182 (k : ℕ) (hk : k < 64) : fixed 182 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b182_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b182_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b182_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b182_48 ⟨k-48,by omega⟩
private theorem b183_0 (i : Fin 16) : fixed 183 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 183 (0+j.val) (77585760371129068626394291566754953818650705864258555676748982691123954026157027885056 >>> (18*j.val))=true) i)
private theorem b183_16 (i : Fin 16) : fixed 183 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 183 (16+j.val) (244654977580675871894223008519870756933867419345041979700697796256873856267866930749440 >>> (18*j.val))=true) i)
private theorem b183_32 (i : Fin 16) : fixed 183 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 183 (32+j.val) (490169303823902621865443892301881750216789572523408389140381899195771598053992088862976 >>> (18*j.val))=true) i)
private theorem b183_48 (i : Fin 16) : fixed 183 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 183 (48+j.val) (490417443508637455044937880205053699786405525069086505557154487512449436195184764259712 >>> (18*j.val))=true) i)
theorem byMask183 (k : ℕ) (hk : k < 64) : fixed 183 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b183_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b183_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b183_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b183_48 ⟨k-48,by omega⟩
private theorem b184_0 (i : Fin 8) : fixed 184 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 184 (0+j.val) (1220439001062411270938198016 >>> (12*j.val))=true) i)
theorem byMask184 (k : ℕ) (hk : k < 8) : fixed 184 k := by
  simpa only [Nat.zero_add] using b184_0 ⟨k,by omega⟩
private theorem b185_0 (i : Fin 16) : fixed 185 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 185 (0+j.val) (245862192374113214621749110334786669064482068894856294874994306143518720 >>> (15*j.val))=true) i)
private theorem b185_16 (i : Fin 16) : fixed 185 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 185 (16+j.val) (1559565881170275106558928656635757253514059409672426863102807260875259922 >>> (15*j.val))=true) i)
private theorem b185_32 (i : Fin 16) : fixed 185 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 185 (32+j.val) (1565817784976302449622369982233403556639626625218251034237117600375390240 >>> (15*j.val))=true) i)
private theorem b185_48 (i : Fin 16) : fixed 185 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 185 (48+j.val) (1573585527760510859007191683843274474459886795414361288695864636041551878 >>> (15*j.val))=true) i)
theorem byMask185 (k : ℕ) (hk : k < 64) : fixed 185 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b185_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b185_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b185_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b185_48 ⟨k-48,by omega⟩
private theorem b186_0 (i : Fin 16) : fixed 186 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 186 (0+j.val) (248126827057209583728672727719790848714509033873296774857985438121230336 >>> (15*j.val))=true) i)
private theorem b186_16 (i : Fin 16) : fixed 186 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 186 (16+j.val) (1559545977146440545561727456680320539041587368504735357084168253669441554 >>> (15*j.val))=true) i)
private theorem b186_32 (i : Fin 16) : fixed 186 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 186 (32+j.val) (1124971881521778554698467372053999924129075891931989351359461338570047520 >>> (15*j.val))=true) i)
private theorem b186_48 (i : Fin 16) : fixed 186 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 186 (48+j.val) (1573585527349938188699019718397801762579882552761714634519879587052347398 >>> (15*j.val))=true) i)
theorem byMask186 (k : ℕ) (hk : k < 64) : fixed 186 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b186_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b186_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b186_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b186_48 ⟨k-48,by omega⟩
private theorem b187_0 (i : Fin 16) : fixed 187 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 187 (0+j.val) (118381677420729433321564117210545641127055035455243304916910442956666834972625269161984 >>> (18*j.val))=true) i)
private theorem b187_16 (i : Fin 16) : fixed 187 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 187 (16+j.val) (438928347432891366060110250994042414855536453142405416919433927095772301106721442570240 >>> (18*j.val))=true) i)
private theorem b187_32 (i : Fin 16) : fixed 187 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 187 (32+j.val) (46512324741458233097888706621485873935822050073150575812665386894944186160320228753664 >>> (18*j.val))=true) i)
private theorem b187_48 (i : Fin 16) : fixed 187 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 187 (48+j.val) (442822211267218989863856542076630765884934795434366145291047960444379375653509618753920 >>> (18*j.val))=true) i)
theorem byMask187 (k : ℕ) (hk : k < 64) : fixed 187 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b187_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b187_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b187_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b187_48 ⟨k-48,by omega⟩
private theorem b188_0 (i : Fin 16) : fixed 188 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 188 (0+j.val) (52573451046590890081117229857667791083879194081716444621721358288846848 >>> (15*j.val))=true) i)
private theorem b188_16 (i : Fin 16) : fixed 188 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 188 (16+j.val) (110161586081999321162734898173827230524847066127778102045205582221475970 >>> (15*j.val))=true) i)
private theorem b188_32 (i : Fin 16) : fixed 188 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 188 (32+j.val) (213043156855287481706748754227505303218941098823650699327828243920584964 >>> (15*j.val))=true) i)
private theorem b188_48 (i : Fin 16) : fixed 188 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 188 (48+j.val) (220807753932913561722649291257527944290299682643617667792296704252346758 >>> (15*j.val))=true) i)
theorem byMask188 (k : ℕ) (hk : k < 64) : fixed 188 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b188_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b188_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b188_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b188_48 ⟨k-48,by omega⟩
private theorem b189_0 (i : Fin 16) : fixed 189 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 189 (0+j.val) (116668530106541717174653571874685009767806624295830462688038023478806358756966374047744 >>> (18*j.val))=true) i)
private theorem b189_16 (i : Fin 16) : fixed 189 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 189 (16+j.val) (243912708927431411986683680111082391691410328270269100391891892951705604759682426340480 >>> (18*j.val))=true) i)
private theorem b189_32 (i : Fin 16) : fixed 189 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 189 (32+j.val) (318553533663595008967592489230084861895440505291205959976768415242773970980580312236064 >>> (18*j.val))=true) i)
private theorem b189_48 (i : Fin 16) : fixed 189 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 189 (48+j.val) (62150464018376674881850051951498150263923740119924409081352474771681172873022374415408 >>> (18*j.val))=true) i)
theorem byMask189 (k : ℕ) (hk : k < 64) : fixed 189 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b189_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b189_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b189_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b189_48 ⟨k-48,by omega⟩
private theorem b190_0 (i : Fin 16) : fixed 190 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 190 (0+j.val) (14797855576526475901394021717686446470689822900905359856518845789396630174972013182976 >>> (18*j.val))=true) i)
private theorem b190_16 (i : Fin 16) : fixed 190 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 190 (16+j.val) (30581970853990507673672889939381098997774229433337677473564884602886684093450326901776 >>> (18*j.val))=true) i)
private theorem b190_32 (i : Fin 16) : fixed 190 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 190 (32+j.val) (318553533664089728032952080189046819382502516564671080064882656545975697226861926942752 >>> (18*j.val))=true) i)
private theorem b190_48 (i : Fin 16) : fixed 190 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 190 (48+j.val) (62150464018376676014122638049460528067788544288188399642088368374956005146502587485232 >>> (18*j.val))=true) i)
theorem byMask190 (k : ℕ) (hk : k < 64) : fixed 190 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b190_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b190_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b190_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b190_48 ⟨k-48,by omega⟩
private theorem b191_0 (i : Fin 16) : fixed 191 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (0+j.val) (4165181136729557396941206592167865185250814716324520212121254084690390033199175258653343126019637248 >>> (21*j.val))=true) i)
private theorem b191_16 (i : Fin 16) : fixed 191 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (16+j.val) (68654927086351043835835194097356725826305390337902137285412741627925882840296723856075425496598904832 >>> (21*j.val))=true) i)
private theorem b191_32 (i : Fin 16) : fixed 191 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (32+j.val) (89664511878144569301307585570075071972194296068999046921241491746445236497328797002749515618615035904 >>> (21*j.val))=true) i)
private theorem b191_48 (i : Fin 16) : fixed 191 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (48+j.val) (17493742147541640225481452046992340331854814248866777653416823948776742756369643373893672303679529344 >>> (21*j.val))=true) i)
private theorem b191_64 (i : Fin 16) : fixed 191 (64+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (64+j.val) (124985619084010481317379747014524964922850528161515336669101220239375927731932526126196750158787547136 >>> (21*j.val))=true) i)
private theorem b191_80 (i : Fin 16) : fixed 191 (80+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (80+j.val) (125557821972355723689831493362551371958533097056004029583987234179405751375583336173129308540544549440 >>> (21*j.val))=true) i)
private theorem b191_96 (i : Fin 16) : fixed 191 (96+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (96+j.val) (126643053192266507128757737642273928042945029674529065598872297242405929415937971314585012966993729536 >>> (21*j.val))=true) i)
private theorem b191_112 (i : Fin 16) : fixed 191 (112+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (112+j.val) (126651747377868985151064203370091826684856648572784948618875021422393796768854355192362378387014226816 >>> (21*j.val))=true) i)
private theorem b191_128 (i : Fin 16) : fixed 191 (128+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (128+j.val) (127377603967360114102026315673129019225006252996277580446887029267016534733115090156241779862058631168 >>> (21*j.val))=true) i)
private theorem b191_144 (i : Fin 16) : fixed 191 (144+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (144+j.val) (51374980053518560081986645439351744355766023468022304300408236730809450731940465405787243776525795458 >>> (21*j.val))=true) i)
private theorem b191_160 (i : Fin 16) : fixed 191 (160+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (160+j.val) (48106878089005231445382128595290564276967906117770846378442730879816932505789730918844699207254673538 >>> (21*j.val))=true) i)
private theorem b191_176 (i : Fin 16) : fixed 191 (176+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (176+j.val) (129043715801802615733526757872338571374295772312113724857692011293169545357271275188333080649027641728 >>> (21*j.val))=true) i)
private theorem b191_192 (i : Fin 16) : fixed 191 (192+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (192+j.val) (125557821972355723689831493362551371958533097056003872632088784471518415843073557543454550425825193984 >>> (21*j.val))=true) i)
private theorem b191_208 (i : Fin 16) : fixed 191 (208+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (208+j.val) (68757654719727215544731450230345320171063723309772274450786842245591404839558032583856214529488258563 >>> (21*j.val))=true) i)
private theorem b191_224 (i : Fin 16) : fixed 191 (224+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (224+j.val) (99515883686869787816575524796385212144028622660047511386748144276698944907865551000971475533966362627 >>> (21*j.val))=true) i)
private theorem b191_240 (i : Fin 16) : fixed 191 (240+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (240+j.val) (138886415506295449136608350277553781881697927090435303956340456752292351203411753592904109777306467328 >>> (21*j.val))=true) i)
private theorem b191_256 (i : Fin 16) : fixed 191 (256+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (256+j.val) (138211478379407647406992481101873518027765516516754665583151293621474807821808777213078042700057413632 >>> (21*j.val))=true) i)
private theorem b191_272 (i : Fin 16) : fixed 191 (272+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (272+j.val) (69065243116791110909206556238557158784263551306837801015615955035461154939408043369734698232349460610 >>> (21*j.val))=true) i)
private theorem b191_288 (i : Fin 16) : fixed 191 (288+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (288+j.val) (86657367244706241600539544556047048491259744942515063688711664822730751834963620639801326508771919876 >>> (21*j.val))=true) i)
private theorem b191_304 (i : Fin 16) : fixed 191 (304+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (304+j.val) (139877579558179476873925649200560683496029199729639271566144164457385267387379541568802702310004255104 >>> (21*j.val))=true) i)
private theorem b191_320 (i : Fin 16) : fixed 191 (320+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (320+j.val) (126643053192266507128757737642273928042945029674528935844253450638461397820770348976090615893101642048 >>> (21*j.val))=true) i)
private theorem b191_336 (i : Fin 16) : fixed 191 (336+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (336+j.val) (99515883686869787816575524796385212144028622660047455369969716780160871898272025007924973765646778690 >>> (21*j.val))=true) i)
private theorem b191_352 (i : Fin 16) : fixed 191 (352+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (352+j.val) (100601099903158962913754926362244095129996777589995833675883055703459572916333055916072437978177374213 >>> (21*j.val))=true) i)
private theorem b191_368 (i : Fin 16) : fixed 191 (368+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (368+j.val) (139971629782204660048122336148026466683880962786866402776345000915939482373575272435029378927227768128 >>> (21*j.val))=true) i)
private theorem b191_384 (i : Fin 16) : fixed 191 (384+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (384+j.val) (135943233311620172595225961923883553844095021118959038004276169089566720335380933582112923559076585856 >>> (21*j.val))=true) i)
private theorem b191_400 (i : Fin 16) : fixed 191 (400+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (400+j.val) (138847958353655487494701260205948861725319390601133809194735631239118717283210717951634472313140371840 >>> (21*j.val))=true) i)
private theorem b191_416 (i : Fin 16) : fixed 191 (416+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (416+j.val) (137510964357942494558554907108261260181080074080133320974284600826825450659822432973838237873480952192 >>> (21*j.val))=true) i)
private theorem b191_432 (i : Fin 16) : fixed 191 (432+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (432+j.val) (139941859448704310238885781982587566515247294881716185951108880725969250713244260643462764850665713024 >>> (21*j.val))=true) i)
private theorem b191_448 (i : Fin 16) : fixed 191 (448+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (448+j.val) (126651747377868985151064203370091826684856648572784632031255109695945437433071329340310734715161379264 >>> (21*j.val))=true) i)
private theorem b191_464 (i : Fin 16) : fixed 191 (464+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (464+j.val) (138886415506295449136608350277553781881697927090435277751906954975683118794036144196400222098053234176 >>> (21*j.val))=true) i)
private theorem b191_480 (i : Fin 16) : fixed 191 (480+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (480+j.val) (139971629782204660048122336148026466683880962786866409101750590477121069342448980248974439481588550080 >>> (21*j.val))=true) i)
private theorem b191_496 (i : Fin 16) : fixed 191 (496+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 191 (496+j.val) (139980308388684168477940624049486240191974122869485205891932009527281925343493322286436254595508600192 >>> (21*j.val))=true) i)
theorem byMask191 (k : ℕ) (hk : k < 512) : fixed 191 k := by
  by_cases h256 : k < 256
  ·
    by_cases h128 : k < 128
    ·
      by_cases h64 : k < 64
      ·
        by_cases h32 : k < 32
        ·
          by_cases h16 : k < 16
          ·
            simpa only [Nat.zero_add] using b191_0 ⟨k,by omega⟩
          ·
            have he : 16+(k-16)=k := by omega
            simpa only [he] using b191_16 ⟨k-16,by omega⟩
        ·
          by_cases h48 : k < 48
          ·
            have he : 32+(k-32)=k := by omega
            simpa only [he] using b191_32 ⟨k-32,by omega⟩
          ·
            have he : 48+(k-48)=k := by omega
            simpa only [he] using b191_48 ⟨k-48,by omega⟩
      ·
        by_cases h96 : k < 96
        ·
          by_cases h80 : k < 80
          ·
            have he : 64+(k-64)=k := by omega
            simpa only [he] using b191_64 ⟨k-64,by omega⟩
          ·
            have he : 80+(k-80)=k := by omega
            simpa only [he] using b191_80 ⟨k-80,by omega⟩
        ·
          by_cases h112 : k < 112
          ·
            have he : 96+(k-96)=k := by omega
            simpa only [he] using b191_96 ⟨k-96,by omega⟩
          ·
            have he : 112+(k-112)=k := by omega
            simpa only [he] using b191_112 ⟨k-112,by omega⟩
    ·
      by_cases h192 : k < 192
      ·
        by_cases h160 : k < 160
        ·
          by_cases h144 : k < 144
          ·
            have he : 128+(k-128)=k := by omega
            simpa only [he] using b191_128 ⟨k-128,by omega⟩
          ·
            have he : 144+(k-144)=k := by omega
            simpa only [he] using b191_144 ⟨k-144,by omega⟩
        ·
          by_cases h176 : k < 176
          ·
            have he : 160+(k-160)=k := by omega
            simpa only [he] using b191_160 ⟨k-160,by omega⟩
          ·
            have he : 176+(k-176)=k := by omega
            simpa only [he] using b191_176 ⟨k-176,by omega⟩
      ·
        by_cases h224 : k < 224
        ·
          by_cases h208 : k < 208
          ·
            have he : 192+(k-192)=k := by omega
            simpa only [he] using b191_192 ⟨k-192,by omega⟩
          ·
            have he : 208+(k-208)=k := by omega
            simpa only [he] using b191_208 ⟨k-208,by omega⟩
        ·
          by_cases h240 : k < 240
          ·
            have he : 224+(k-224)=k := by omega
            simpa only [he] using b191_224 ⟨k-224,by omega⟩
          ·
            have he : 240+(k-240)=k := by omega
            simpa only [he] using b191_240 ⟨k-240,by omega⟩
  ·
    by_cases h384 : k < 384
    ·
      by_cases h320 : k < 320
      ·
        by_cases h288 : k < 288
        ·
          by_cases h272 : k < 272
          ·
            have he : 256+(k-256)=k := by omega
            simpa only [he] using b191_256 ⟨k-256,by omega⟩
          ·
            have he : 272+(k-272)=k := by omega
            simpa only [he] using b191_272 ⟨k-272,by omega⟩
        ·
          by_cases h304 : k < 304
          ·
            have he : 288+(k-288)=k := by omega
            simpa only [he] using b191_288 ⟨k-288,by omega⟩
          ·
            have he : 304+(k-304)=k := by omega
            simpa only [he] using b191_304 ⟨k-304,by omega⟩
      ·
        by_cases h352 : k < 352
        ·
          by_cases h336 : k < 336
          ·
            have he : 320+(k-320)=k := by omega
            simpa only [he] using b191_320 ⟨k-320,by omega⟩
          ·
            have he : 336+(k-336)=k := by omega
            simpa only [he] using b191_336 ⟨k-336,by omega⟩
        ·
          by_cases h368 : k < 368
          ·
            have he : 352+(k-352)=k := by omega
            simpa only [he] using b191_352 ⟨k-352,by omega⟩
          ·
            have he : 368+(k-368)=k := by omega
            simpa only [he] using b191_368 ⟨k-368,by omega⟩
    ·
      by_cases h448 : k < 448
      ·
        by_cases h416 : k < 416
        ·
          by_cases h400 : k < 400
          ·
            have he : 384+(k-384)=k := by omega
            simpa only [he] using b191_384 ⟨k-384,by omega⟩
          ·
            have he : 400+(k-400)=k := by omega
            simpa only [he] using b191_400 ⟨k-400,by omega⟩
        ·
          by_cases h432 : k < 432
          ·
            have he : 416+(k-416)=k := by omega
            simpa only [he] using b191_416 ⟨k-416,by omega⟩
          ·
            have he : 432+(k-432)=k := by omega
            simpa only [he] using b191_432 ⟨k-432,by omega⟩
      ·
        by_cases h480 : k < 480
        ·
          by_cases h464 : k < 464
          ·
            have he : 448+(k-448)=k := by omega
            simpa only [he] using b191_448 ⟨k-448,by omega⟩
          ·
            have he : 464+(k-464)=k := by omega
            simpa only [he] using b191_464 ⟨k-464,by omega⟩
        ·
          by_cases h496 : k < 496
          ·
            have he : 480+(k-480)=k := by omega
            simpa only [he] using b191_480 ⟨k-480,by omega⟩
          ·
            have he : 496+(k-496)=k := by omega
            simpa only [he] using b191_496 ⟨k-496,by omega⟩
end Sun34.Cube
