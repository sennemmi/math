import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b224_0 (i : Fin 8) : fixed 224 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 224 (0+j.val) (582046801615666057216 >>> (9*j.val))=true) i)
theorem byMask224 (k : ℕ) (hk : k < 8) : fixed 224 k := by
  simpa only [Nat.zero_add] using b224_0 ⟨k,by omega⟩
private theorem b225_0 (i : Fin 8) : fixed 225 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 225 (0+j.val) (69461886935698078704936718336 >>> (12*j.val))=true) i)
theorem byMask225 (k : ℕ) (hk : k < 8) : fixed 225 k := by
  simpa only [Nat.zero_add] using b225_0 ⟨k,by omega⟩
private theorem b226_0 (i : Fin 8) : fixed 226 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 226 (0+j.val) (8815515786176886264853430272 >>> (12*j.val))=true) i)
theorem byMask226 (k : ℕ) (hk : k < 8) : fixed 226 k := by
  simpa only [Nat.zero_add] using b226_0 ⟨k,by omega⟩
private theorem b227_0 (i : Fin 16) : fixed 227 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 227 (0+j.val) (414925455150149970800710814825741559469750263669031570958488739934142464 >>> (15*j.val))=true) i)
private theorem b227_16 (i : Fin 16) : fixed 227 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 227 (16+j.val) (859023180335020840905865229323991975622878698389991694334606497760478210 >>> (15*j.val))=true) i)
private theorem b227_32 (i : Fin 16) : fixed 227 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 227 (32+j.val) (1686605071855374610441131744145873282548834659325893803309119165623044100 >>> (15*j.val))=true) i)
private theorem b227_48 (i : Fin 16) : fixed 227 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 227 (48+j.val) (1742682632818849875395452739862224056335669898971532508778484619428793350 >>> (15*j.val))=true) i)
theorem byMask227 (k : ℕ) (hk : k < 64) : fixed 227 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b227_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b227_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b227_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b227_48 ⟨k-48,by omega⟩
private theorem b228_0 (i : Fin 8) : fixed 228 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 228 (0+j.val) (1218855191790854213789061120 >>> (12*j.val))=true) i)
theorem byMask228 (k : ℕ) (hk : k < 8) : fixed 228 k := by
  simpa only [Nat.zero_add] using b228_0 ⟨k,by omega⟩
private theorem b229_0 (i : Fin 16) : fixed 229 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 229 (0+j.val) (1552523783151226216282700525779722842933422999658569380698832958555979776 >>> (15*j.val))=true) i)
private theorem b229_16 (i : Fin 16) : fixed 229 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 229 (16+j.val) (689908244581567361083775146971420197800753213737991374875799861344894994 >>> (15*j.val))=true) i)
private theorem b229_32 (i : Fin 16) : fixed 229 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 229 (32+j.val) (1124965154699154414981156544776416724854052372416939484558355082443358468 >>> (15*j.val))=true) i)
private theorem b229_48 (i : Fin 16) : fixed 229 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 229 (48+j.val) (1573592150505781695440692644568344676105240492513663990213657117289087408 >>> (15*j.val))=true) i)
theorem byMask229 (k : ℕ) (hk : k < 64) : fixed 229 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b229_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b229_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b229_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b229_48 ⟨k-48,by omega⟩
private theorem b230_0 (i : Fin 16) : fixed 230 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 230 (0+j.val) (199781498394277969926412879493438414422846026521477637335771083318788096 >>> (15*j.val))=true) i)
private theorem b230_16 (i : Fin 16) : fixed 230 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 230 (16+j.val) (108651828452761052590681890145167886129828972061696586099693272772968466 >>> (15*j.val))=true) i)
private theorem b230_32 (i : Fin 16) : fixed 230 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 230 (32+j.val) (165514469041782861181500200545055040793068736174341602509546046224367876 >>> (15*j.val))=true) i)
private theorem b230_48 (i : Fin 16) : fixed 230 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 230 (48+j.val) (220808583222916872448629268101778879631288232989496026851944971034427824 >>> (15*j.val))=true) i)
theorem byMask230 (k : ℕ) (hk : k < 64) : fixed 230 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b230_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b230_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b230_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b230_48 ⟨k-48,by omega⟩
private theorem b231_0 (i : Fin 16) : fixed 231 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 231 (0+j.val) (436264045146696221661078311104592237794968975997026466888265073544942319724529285332992 >>> (18*j.val))=true) i)
private theorem b231_16 (i : Fin 16) : fixed 231 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 231 (16+j.val) (461397964500486904797945211900196056984241350034473913620018877532083068182548816863248 >>> (18*j.val))=true) i)
private theorem b231_32 (i : Fin 16) : fixed 231 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 231 (32+j.val) (59368568370004083562846547043750692561320903381574067712669281034172527333228309250052 >>> (18*j.val))=true) i)
private theorem b231_48 (i : Fin 16) : fixed 231 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 231 (48+j.val) (489673948395535212584776629270937609379443231168572932802130994816693147814745521807366 >>> (18*j.val))=true) i)
theorem byMask231 (k : ℕ) (hk : k < 64) : fixed 231 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b231_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b231_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b231_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b231_48 ⟨k-48,by omega⟩
private theorem b232_0 (i : Fin 8) : fixed 232 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 232 (0+j.val) (1218852608742189805051351040 >>> (12*j.val))=true) i)
theorem byMask232 (k : ℕ) (hk : k < 8) : fixed 232 k := by
  simpa only [Nat.zero_add] using b232_0 ⟨k,by omega⟩
private theorem b233_0 (i : Fin 16) : fixed 233 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 233 (0+j.val) (1550259146845209788512485953555568003329849749466627091668745914180435968 >>> (15*j.val))=true) i)
private theorem b233_16 (i : Fin 16) : fixed 233 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 233 (16+j.val) (688398487028292219776308461572186753345373952688347164734775995098497042 >>> (15*j.val))=true) i)
private theorem b233_32 (i : Fin 16) : fixed 233 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 233 (32+j.val) (1124935562690814888264783340139412985483440474804216826158480906582524164 >>> (15*j.val))=true) i)
private theorem b233_48 (i : Fin 16) : fixed 233 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 233 (48+j.val) (1573592150505781405797725915446472599358374893636182962942278091211801008 >>> (15*j.val))=true) i)
theorem byMask233 (k : ℕ) (hk : k < 64) : fixed 233 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b233_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b233_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b233_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b233_48 ⟨k-48,by omega⟩
private theorem b234_0 (i : Fin 16) : fixed 234 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 234 (0+j.val) (197516862760349755282162692262453511930535537228130085889632643804594176 >>> (15*j.val))=true) i)
private theorem b234_16 (i : Fin 16) : fixed 234 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 234 (16+j.val) (108654040011589803516499376526285387653926131840606700922754247292420114 >>> (15*j.val))=true) i)
private theorem b234_32 (i : Fin 16) : fixed 234 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 234 (32+j.val) (158692007141192411007873351443902008897706639446311252396506408145780996 >>> (15*j.val))=true) i)
private theorem b234_48 (i : Fin 16) : fixed 234 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 234 (48+j.val) (220808583216589553899359443936333801179532102366915398386014897181295024 >>> (15*j.val))=true) i)
theorem byMask234 (k : ℕ) (hk : k < 64) : fixed 234 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b234_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b234_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b234_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b234_48 ⟨k-48,by omega⟩
private theorem b235_0 (i : Fin 16) : fixed 235 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 235 (0+j.val) (116590043199330662747364378797034998093782184547649346825833589657922254111303931002880 >>> (18*j.val))=true) i)
private theorem b235_16 (i : Fin 16) : fixed 235 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 235 (16+j.val) (240950643404423257636700183668288242510259784211290835219298584763263189370213478440962 >>> (18*j.val))=true) i)
private theorem b235_32 (i : Fin 16) : fixed 235 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 235 (32+j.val) (59368568373961836085512455290062213708896691971688530279019099669733807404217726418948 >>> (18*j.val))=true) i)
private theorem b235_48 (i : Fin 16) : fixed 235 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 235 (48+j.val) (489673948395535221643272027637749746318910480075716017660337960017747817237232540475398 >>> (18*j.val))=true) i)
theorem byMask235 (k : ℕ) (hk : k < 64) : fixed 235 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b235_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b235_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b235_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b235_48 ⟨k-48,by omega⟩
private theorem b236_0 (i : Fin 16) : fixed 236 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 236 (0+j.val) (197513810550466053269523646470323465923807628593202614447585991720206336 >>> (15*j.val))=true) i)
private theorem b236_16 (i : Fin 16) : fixed 236 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 236 (16+j.val) (110161550911228809340750879920015751648733508533423650359447895352606738 >>> (15*j.val))=true) i)
private theorem b236_32 (i : Fin 16) : fixed 236 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 236 (32+j.val) (164730103205945054064088637847266586555647238055245944501063315279087620 >>> (15*j.val))=true) i)
private theorem b236_48 (i : Fin 16) : fixed 236 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 236 (48+j.val) (220808686889000948291556071130837593500875656463356941305926239320048048 >>> (15*j.val))=true) i)
theorem byMask236 (k : ℕ) (hk : k < 64) : fixed 236 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b236_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b236_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b236_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b236_48 ⟨k-48,by omega⟩
private theorem b237_0 (i : Fin 16) : fixed 237 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 237 (0+j.val) (117546204188611859988120722260587276837301315254285473560980281816488483010095721218048 >>> (18*j.val))=true) i)
private theorem b237_16 (i : Fin 16) : fixed 237 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 237 (16+j.val) (461398031369881967038398688443995389179495798913187463820941481341509676272656568353792 >>> (18*j.val))=true) i)
private theorem b237_32 (i : Fin 16) : fixed 237 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 237 (32+j.val) (442043908078046429469026779191003829141940301384900467089034184610691952691676728788996 >>> (18*j.val))=true) i)
private theorem b237_48 (i : Fin 16) : fixed 237 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 237 (48+j.val) (442076896898731402499557858987826920831737913509253430710744165475142092603810651856902 >>> (18*j.val))=true) i)
theorem byMask237 (k : ℕ) (hk : k < 64) : fixed 237 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b237_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b237_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b237_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b237_48 ⟨k-48,by omega⟩
private theorem b238_0 (i : Fin 16) : fixed 238 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 238 (0+j.val) (443913540585414777549479327410912775310381936230741880624463561735978390012172594839552 >>> (18*j.val))=true) i)
private theorem b238_16 (i : Fin 16) : fixed 238 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 238 (16+j.val) (30171702036181184102523245306653049638719404180973744214093807439206388046484654588928 >>> (18*j.val))=true) i)
private theorem b238_32 (i : Fin 16) : fixed 238 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 238 (32+j.val) (365312518245272011991001083109211962917836783933294510185101427292032713529875571410948 >>> (18*j.val))=true) i)
private theorem b238_48 (i : Fin 16) : fixed 238 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 238 (48+j.val) (61315039017915369607104582033610932374699422424900985169699366038435525539444609974278 >>> (18*j.val))=true) i)
theorem byMask238 (k : ℕ) (hk : k < 64) : fixed 238 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b238_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b238_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b238_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b238_48 ⟨k-48,by omega⟩
private theorem b239_0 (i : Fin 16) : fixed 239 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (0+j.val) (32809813221277229505887787860374626748151057914463484570580846666271434844101320802514983223595892736 >>> (21*j.val))=true) i)
private theorem b239_16 (i : Fin 16) : fixed 239 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (16+j.val) (129868532614877853375471855357341318156346197115702871429599340143968291923975580539668160910180491264 >>> (21*j.val))=true) i)
private theorem b239_32 (i : Fin 16) : fixed 239 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (32+j.val) (16681909217512486098096183317643816907180309497721681764263283937578429328916845876302700193175846944 >>> (21*j.val))=true) i)
private theorem b239_48 (i : Fin 16) : fixed 239 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (48+j.val) (137801066594161715306287368579227842418377623862716120484468546484396757539323521035922965623497490438 >>> (21*j.val))=true) i)
private theorem b239_64 (i : Fin 16) : fixed 239 (64+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (64+j.val) (21629656596031283493016353493110361801284006487233395724454617213528633451195373785729295513146392576 >>> (21*j.val))=true) i)
private theorem b239_80 (i : Fin 16) : fixed 239 (80+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (80+j.val) (25987473124997092358811860423673266326575885409118823732645024374199904245591369467981596544742203401 >>> (21*j.val))=true) i)
private theorem b239_96 (i : Fin 16) : fixed 239 (96+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (96+j.val) (34744883605097566033532445765232559011526959932556525363711331796312464459898187028553415682829893664 >>> (21*j.val))=true) i)
private theorem b239_112 (i : Fin 16) : fixed 239 (112+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (112+j.val) (34753562350819740172848639097276851310503312069735061529638254883441088124742931384904964914617548814 >>> (21*j.val))=true) i)
private theorem b239_128 (i : Fin 16) : fixed 239 (128+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (128+j.val) (39109478604992493546195970106257282238231868684828062909704943200792838157833425087285279453868466176 >>> (21*j.val))=true) i)
private theorem b239_144 (i : Fin 16) : fixed 239 (144+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (144+j.val) (129611316055094090612062952806224810824285180059901887837274775260810144448150695621419787000568356994 >>> (21*j.val))=true) i)
private theorem b239_160 (i : Fin 16) : fixed 239 (160+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (160+j.val) (103360235007822100484557191531390076797320735820230206389317121511340949635251888638991271687796834466 >>> (21*j.val))=true) i)
private theorem b239_176 (i : Fin 16) : fixed 239 (176+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (176+j.val) (52233385133359159793162101950795615733158545229357404572516819532910239901386838205363609772856385542 >>> (21*j.val))=true) i)
private theorem b239_192 (i : Fin 16) : fixed 239 (192+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (192+j.val) (25987473124997092358811860423673266326575885409119066310241703347370429131030270537245562136252493824 >>> (21*j.val))=true) i)
private theorem b239_208 (i : Fin 16) : fixed 239 (208+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (208+j.val) (129882950576357054609357157811787297177208017213188112024047847661973813062030138434238819560575213784 >>> (21*j.val))=true) i)
private theorem b239_224 (i : Fin 16) : fixed 239 (224+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (224+j.val) (95435879522439408688243697546859279237239340768440302581072575822615726115770403031404250317635858656 >>> (21*j.val))=true) i)
private theorem b239_240 (i : Fin 16) : fixed 239 (240+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (240+j.val) (130978720748301780878731997103758264609790046332630660617395638391709386060721033359220351912216473648 >>> (21*j.val))=true) i)
private theorem b239_256 (i : Fin 16) : fixed 239 (256+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (256+j.val) (126606433128539740583748586729147901352394668490657347131370341561594728765554715666361465994070736928 >>> (21*j.val))=true) i)
private theorem b239_272 (i : Fin 16) : fixed 239 (272+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (272+j.val) (132070718740979609011424642384403849869593828549314106262987130290510906097274656081356412436139229346 >>> (21*j.val))=true) i)
private theorem b239_288 (i : Fin 16) : fixed 239 (288+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (288+j.val) (132354148954188574749559481030202624706943708072925896454031191921671373728115531807190550650569244960 >>> (21*j.val))=true) i)
private theorem b239_304 (i : Fin 16) : fixed 239 (304+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (304+j.val) (139730388417984630208880921842533636525554292884410263069545925295258612840524375884139410297811320870 >>> (21*j.val))=true) i)
private theorem b239_320 (i : Fin 16) : fixed 239 (320+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (320+j.val) (34744883605097566033532445765232559011526959932556231561323048716924318350944527401341329645806571525 >>> (21*j.val))=true) i)
private theorem b239_336 (i : Fin 16) : fixed 239 (336+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (336+j.val) (95435879522439408688243697546859279237239340768440225844704844163188465194542842983696430550805127301 >>> (21*j.val))=true) i)
private theorem b239_352 (i : Fin 16) : fixed 239 (352+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (352+j.val) (104193303375488236114273462019620510008619844230722878028646235116590488817634318685344909167999336800 >>> (21*j.val))=true) i)
private theorem b239_368 (i : Fin 16) : fixed 239 (368+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (368+j.val) (139736128885874531711258668627278300985277241388316012302934711940433835703407158252973597537527681077 >>> (21*j.val))=true) i)
private theorem b239_384 (i : Fin 16) : fixed 239 (384+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (384+j.val) (109120024551430766345619689968436491650970462188143155178982285005175046678164367972227753934711881734 >>> (21*j.val))=true) i)
private theorem b239_400 (i : Fin 16) : fixed 239 (400+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (400+j.val) (130978111570656021931850427950738181843374132650562634254850326470172429199488411184909415546561961990 >>> (21*j.val))=true) i)
private theorem b239_416 (i : Fin 16) : fixed 239 (416+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (416+j.val) (120050872303501769392551350992881787784434480806175273875371658462498187577345747652183149516171722790 >>> (21*j.val))=true) i)
private theorem b239_432 (i : Fin 16) : fixed 239 (432+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (432+j.val) (139744205590708984387394538100106757232136888689437708566693518037162770718628048969620414038112141366 >>> (21*j.val))=true) i)
private theorem b239_448 (i : Fin 16) : fixed 239 (448+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (448+j.val) (34753562350819740172848639097276851310503312069735138187315275365300698121964126460166423614282530823 >>> (21*j.val))=true) i)
private theorem b239_464 (i : Fin 16) : fixed 239 (464+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (464+j.val) (130978720748301780878731997103758264609790046332630450151269710920707533993069252780358674794968490040 >>> (21*j.val))=true) i)
private theorem b239_480 (i : Fin 16) : fixed 239 (480+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (480+j.val) (139736128885874531711258668627278300985277241388316064901650894420909829338722833516821698822409044007 >>> (21*j.val))=true) i)
private theorem b239_496 (i : Fin 16) : fixed 239 (496+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 239 (496+j.val) (139744815723729092003929065093592018035860193649990575918874673956371718770941039335881451504536617014 >>> (21*j.val))=true) i)
theorem byMask239 (k : ℕ) (hk : k < 512) : fixed 239 k := by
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
            simpa only [Nat.zero_add] using b239_0 ⟨k,by omega⟩
          ·
            have he : 16+(k-16)=k := by omega
            simpa only [he] using b239_16 ⟨k-16,by omega⟩
        ·
          by_cases h48 : k < 48
          ·
            have he : 32+(k-32)=k := by omega
            simpa only [he] using b239_32 ⟨k-32,by omega⟩
          ·
            have he : 48+(k-48)=k := by omega
            simpa only [he] using b239_48 ⟨k-48,by omega⟩
      ·
        by_cases h96 : k < 96
        ·
          by_cases h80 : k < 80
          ·
            have he : 64+(k-64)=k := by omega
            simpa only [he] using b239_64 ⟨k-64,by omega⟩
          ·
            have he : 80+(k-80)=k := by omega
            simpa only [he] using b239_80 ⟨k-80,by omega⟩
        ·
          by_cases h112 : k < 112
          ·
            have he : 96+(k-96)=k := by omega
            simpa only [he] using b239_96 ⟨k-96,by omega⟩
          ·
            have he : 112+(k-112)=k := by omega
            simpa only [he] using b239_112 ⟨k-112,by omega⟩
    ·
      by_cases h192 : k < 192
      ·
        by_cases h160 : k < 160
        ·
          by_cases h144 : k < 144
          ·
            have he : 128+(k-128)=k := by omega
            simpa only [he] using b239_128 ⟨k-128,by omega⟩
          ·
            have he : 144+(k-144)=k := by omega
            simpa only [he] using b239_144 ⟨k-144,by omega⟩
        ·
          by_cases h176 : k < 176
          ·
            have he : 160+(k-160)=k := by omega
            simpa only [he] using b239_160 ⟨k-160,by omega⟩
          ·
            have he : 176+(k-176)=k := by omega
            simpa only [he] using b239_176 ⟨k-176,by omega⟩
      ·
        by_cases h224 : k < 224
        ·
          by_cases h208 : k < 208
          ·
            have he : 192+(k-192)=k := by omega
            simpa only [he] using b239_192 ⟨k-192,by omega⟩
          ·
            have he : 208+(k-208)=k := by omega
            simpa only [he] using b239_208 ⟨k-208,by omega⟩
        ·
          by_cases h240 : k < 240
          ·
            have he : 224+(k-224)=k := by omega
            simpa only [he] using b239_224 ⟨k-224,by omega⟩
          ·
            have he : 240+(k-240)=k := by omega
            simpa only [he] using b239_240 ⟨k-240,by omega⟩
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
            simpa only [he] using b239_256 ⟨k-256,by omega⟩
          ·
            have he : 272+(k-272)=k := by omega
            simpa only [he] using b239_272 ⟨k-272,by omega⟩
        ·
          by_cases h304 : k < 304
          ·
            have he : 288+(k-288)=k := by omega
            simpa only [he] using b239_288 ⟨k-288,by omega⟩
          ·
            have he : 304+(k-304)=k := by omega
            simpa only [he] using b239_304 ⟨k-304,by omega⟩
      ·
        by_cases h352 : k < 352
        ·
          by_cases h336 : k < 336
          ·
            have he : 320+(k-320)=k := by omega
            simpa only [he] using b239_320 ⟨k-320,by omega⟩
          ·
            have he : 336+(k-336)=k := by omega
            simpa only [he] using b239_336 ⟨k-336,by omega⟩
        ·
          by_cases h368 : k < 368
          ·
            have he : 352+(k-352)=k := by omega
            simpa only [he] using b239_352 ⟨k-352,by omega⟩
          ·
            have he : 368+(k-368)=k := by omega
            simpa only [he] using b239_368 ⟨k-368,by omega⟩
    ·
      by_cases h448 : k < 448
      ·
        by_cases h416 : k < 416
        ·
          by_cases h400 : k < 400
          ·
            have he : 384+(k-384)=k := by omega
            simpa only [he] using b239_384 ⟨k-384,by omega⟩
          ·
            have he : 400+(k-400)=k := by omega
            simpa only [he] using b239_400 ⟨k-400,by omega⟩
        ·
          by_cases h432 : k < 432
          ·
            have he : 416+(k-416)=k := by omega
            simpa only [he] using b239_416 ⟨k-416,by omega⟩
          ·
            have he : 432+(k-432)=k := by omega
            simpa only [he] using b239_432 ⟨k-432,by omega⟩
      ·
        by_cases h480 : k < 480
        ·
          by_cases h464 : k < 464
          ·
            have he : 448+(k-448)=k := by omega
            simpa only [he] using b239_448 ⟨k-448,by omega⟩
          ·
            have he : 464+(k-464)=k := by omega
            simpa only [he] using b239_464 ⟨k-464,by omega⟩
        ·
          by_cases h496 : k < 496
          ·
            have he : 480+(k-480)=k := by omega
            simpa only [he] using b239_480 ⟨k-480,by omega⟩
          ·
            have he : 496+(k-496)=k := by omega
            simpa only [he] using b239_496 ⟨k-496,by omega⟩
end Sun34.Cube
