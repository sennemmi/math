import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b208_0 (i : Fin 8) : fixed 208 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 208 (0+j.val) (4203671345001791000576 >>> (9*j.val))=true) i)
theorem byMask208 (k : ℕ) (hk : k < 8) : fixed 208 k := by
  simpa only [Nat.zero_add] using b208_0 ⟨k,by omega⟩
private theorem b209_0 (i : Fin 8) : fixed 209 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 209 (0+j.val) (69461886572598644103968980992 >>> (12*j.val))=true) i)
theorem byMask209 (k : ℕ) (hk : k < 8) : fixed 209 k := by
  simpa only [Nat.zero_add] using b209_0 ⟨k,by omega⟩
private theorem b210_0 (i : Fin 8) : fixed 210 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 210 (0+j.val) (8815518731315903339004203008 >>> (12*j.val))=true) i)
theorem byMask210 (k : ℕ) (hk : k < 8) : fixed 210 k := by
  simpa only [Nat.zero_add] using b210_0 ⟨k,by omega⟩
private theorem b211_0 (i : Fin 16) : fixed 211 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 211 (0+j.val) (1576712907498531712881755024167367982541598426673972520024756109426589696 >>> (15*j.val))=true) i)
private theorem b211_16 (i : Fin 16) : fixed 211 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 211 (16+j.val) (1630526672433325323087132207741707740901612478978505746521486050778980368 >>> (15*j.val))=true) i)
private theorem b211_32 (i : Fin 16) : fixed 211 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 211 (32+j.val) (1300856269871888993283017289477174191369535928845697435504784810729062432 >>> (15*j.val))=true) i)
private theorem b211_48 (i : Fin 16) : fixed 211 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 211 (48+j.val) (1742682632459582279970472146533652351484166761105369778454039559559143472 >>> (15*j.val))=true) i)
theorem byMask211 (k : ℕ) (hk : k < 64) : fixed 211 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b211_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b211_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b211_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b211_48 ⟨k-48,by omega⟩
private theorem b212_0 (i : Fin 8) : fixed 212 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 212 (0+j.val) (1218855191790855656663191552 >>> (12*j.val))=true) i)
theorem byMask212 (k : ℕ) (hk : k < 8) : fixed 212 k := by
  simpa only [Nat.zero_add] using b212_0 ⟨k,by omega⟩
private theorem b213_0 (i : Fin 16) : fixed 213 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 213 (0+j.val) (1550259147631185562907259494918869053970836571469654728094750153904521216 >>> (15*j.val))=true) i)
private theorem b213_16 (i : Fin 16) : fixed 213 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 213 (16+j.val) (688436118611950950105709400961757332804066889276118995207606403632529426 >>> (15*j.val))=true) i)
private theorem b213_32 (i : Fin 16) : fixed 213 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 213 (32+j.val) (1124971881521784744071456874290435019295249991010977863732496175378596100 >>> (15*j.val))=true) i)
private theorem b213_48 (i : Fin 16) : fixed 213 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 213 (48+j.val) (1573592150505781405797725915446472599358374894469975669057190678847029680 >>> (15*j.val))=true) i)
theorem byMask213 (k : ℕ) (hk : k < 64) : fixed 213 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b213_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b213_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b213_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b213_48 ⟨k-48,by omega⟩
private theorem b214_0 (i : Fin 16) : fixed 214 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 214 (0+j.val) (197516862874237316319189720655136273066023738294945954631697950667177984 >>> (15*j.val))=true) i)
private theorem b214_16 (i : Fin 16) : fixed 214 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 214 (16+j.val) (108669486902799885220954315494089472928901321900569739963997095855423506 >>> (15*j.val))=true) i)
private theorem b214_32 (i : Fin 16) : fixed 214 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 214 (32+j.val) (158720562481660997003959697111504330259859217502540281964188508605153540 >>> (15*j.val))=true) i)
private theorem b214_48 (i : Fin 16) : fixed 214 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 214 (48+j.val) (220808583216589553899359443936333801179532103022477982464476663160242608 >>> (15*j.val))=true) i)
theorem byMask214 (k : ℕ) (hk : k < 64) : fixed 214 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b214_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b214_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b214_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b214_48 ⟨k-48,by omega⟩
private theorem b215_0 (i : Fin 16) : fixed 215 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 215 (0+j.val) (443037059625046256799470466666668061548759608212884878693537887548861873543781753552896 >>> (18*j.val))=true) i)
private theorem b215_16 (i : Fin 16) : fixed 215 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 215 (16+j.val) (458583301834101320896819504380539994000020087652009296183189202253973654574002111315984 >>> (18*j.val))=true) i)
private theorem b215_32 (i : Fin 16) : fixed 215 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 215 (32+j.val) (440103866272783564158318217670359816062580490239098019878680917058191036197479572176928 >>> (18*j.val))=true) i)
private theorem b215_48 (i : Fin 16) : fixed 215 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 215 (48+j.val) (489673948401075658479914067712343600811009545976222321208684768415556906388677489786928 >>> (18*j.val))=true) i)
theorem byMask215 (k : ℕ) (hk : k < 64) : fixed 215 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b215_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b215_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b215_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b215_48 ⟨k-48,by omega⟩
private theorem b216_0 (i : Fin 8) : fixed 216 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 216 (0+j.val) (1218852608742188362177220608 >>> (12*j.val))=true) i)
theorem byMask216 (k : ℕ) (hk : k < 8) : fixed 216 k := by
  simpa only [Nat.zero_add] using b216_0 ⟨k,by omega⟩
private theorem b217_0 (i : Fin 16) : fixed 217 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 217 (0+j.val) (1552523782365250442622548981229028610015077230183024961266580229770739712 >>> (15*j.val))=true) i)
private theorem b217_16 (i : Fin 16) : fixed 217 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 217 (16+j.val) (688416214588116389108508201006320618331594847871485259668176972328534034 >>> (15*j.val))=true) i)
private theorem b217_32 (i : Fin 16) : fixed 217 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 217 (32+j.val) (1131729469250936753447988235476088652192810366210805401913843945864986884 >>> (15*j.val))=true) i)
private theorem b217_48 (i : Fin 16) : fixed 217 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 217 (48+j.val) (1573592150512108724346995739611917677810131023603192743944975328279527856 >>> (15*j.val))=true) i)
theorem byMask217 (k : ℕ) (hk : k < 64) : fixed 217 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b217_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b217_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b217_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b217_48 ⟨k-48,by omega⟩
private theorem b218_0 (i : Fin 16) : fixed 218 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 218 (0+j.val) (199781498280390409160443591958465766221527157906910925387476631394746368 >>> (15*j.val))=true) i)
private theorem b218_16 (i : Fin 16) : fixed 218 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 218 (16+j.val) (110179243376245615570490315803134529225508901818580346251203969506639890 >>> (15*j.val))=true) i)
private theorem b218_32 (i : Fin 16) : fixed 218 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 218 (32+j.val) (158691177806895521120028105339434000000718878977615304855285690427113732 >>> (15*j.val))=true) i)
private theorem b218_48 (i : Fin 16) : fixed 218 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 218 (48+j.val) (220808583216589843542326173058205877926397700546003412474211516125020592 >>> (15*j.val))=true) i)
theorem byMask218 (k : ℕ) (hk : k < 64) : fixed 218 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b218_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b218_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b218_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b218_48 ⟨k-48,by omega⟩
private theorem b219_0 (i : Fin 16) : fixed 219 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 219 (0+j.val) (55595147308907420752138387087160409496422370105756516847463264253582247834306457108480 >>> (18*j.val))=true) i)
private theorem b219_16 (i : Fin 16) : fixed 219 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 219 (16+j.val) (243912008618656686539630369807224104019116682839010579048025741144557482494857138208770 >>> (18*j.val))=true) i)
private theorem b219_32 (i : Fin 16) : fixed 219 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 219 (32+j.val) (440103866276741316681057339744905950500826181297110516986940308408824059126506565156896 >>> (18*j.val))=true) i)
private theorem b219_48 (i : Fin 16) : fixed 219 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 219 (48+j.val) (489673948401075667538410689632253956056833631848623978961839543870107568297425676468272 >>> (18*j.val))=true) i)
theorem byMask219 (k : ℕ) (hk : k < 64) : fixed 219 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b219_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b219_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b219_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b219_48 ⟨k-48,by omega⟩
private theorem b220_0 (i : Fin 16) : fixed 220 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 220 (0+j.val) (1552556058100129098651260240911167486611209937908458527721666029568688128 >>> (15*j.val))=true) i)
private theorem b220_16 (i : Fin 16) : fixed 220 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 220 (16+j.val) (688416214588116389108508201006320618331603721425678576991741362875990034 >>> (15*j.val))=true) i)
private theorem b220_32 (i : Fin 16) : fixed 220 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 220 (32+j.val) (1131758957704971398733665698735738106311082751308041073351508339540246560 >>> (15*j.val))=true) i)
private theorem b220_48 (i : Fin 16) : fixed 220 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 220 (48+j.val) (1573592254178895835582976395374976178925795042465215624994654474234954118 >>> (15*j.val))=true) i)
theorem byMask220 (k : ℕ) (hk : k < 64) : fixed 220 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b220_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b220_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b220_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b220_48 ⟨k-48,by omega⟩
private theorem b221_0 (i : Fin 16) : fixed 221 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 221 (0+j.val) (117546204188611859988097685240724492101228565421291983298182153323564664153912433967104 >>> (18*j.val))=true) i)
private theorem b221_16 (i : Fin 16) : fixed 221 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 221 (16+j.val) (193673985602380762447979559262410111962568309675771817672671707779362619150886576071680 >>> (18*j.val))=true) i)
private theorem b221_32 (i : Fin 16) : fixed 221 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 221 (32+j.val) (474633176757542351871110665632556066046195196312150505789670742485870065557966997686276 >>> (18*j.val))=true) i)
private theorem b221_48 (i : Fin 16) : fixed 221 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 221 (48+j.val) (442820577671416982193966666962493843805253726280890563481024940282848197416597195350022 >>> (18*j.val))=true) i)
theorem byMask221 (k : ℕ) (hk : k < 64) : fixed 221 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b221_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b221_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b221_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b221_48 ⟨k-48,by omega⟩
private theorem b222_0 (i : Fin 16) : fixed 222 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 222 (0+j.val) (443913540585414777549456290391049990572687877620324816998029503453196489977762460991488 >>> (18*j.val))=true) i)
private theorem b222_16 (i : Fin 16) : fixed 222 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 222 (16+j.val) (243819739152318995513337138128115867816365064290928174400506050952760025005486330094592 >>> (18*j.val))=true) i)
private theorem b222_32 (i : Fin 16) : fixed 222 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 222 (32+j.val) (61812213248856956747985049042618812711372530285340963743900184119488141382522466469892 >>> (18*j.val))=true) i)
private theorem b222_48 (i : Fin 16) : fixed 222 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 222 (48+j.val) (62058719785710220973049855004041811494672695817289209394485426144898869914715719139334 >>> (18*j.val))=true) i)
theorem byMask222 (k : ℕ) (hk : k < 64) : fixed 222 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b222_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b222_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b222_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b222_48 ⟨k-48,by omega⟩
private theorem b223_0 (i : Fin 16) : fixed 223 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (0+j.val) (124677110642577685190781605969643719279767055341044896999224698414465839942425139265606405711498051584 >>> (21*j.val))=true) i)
private theorem b223_16 (i : Fin 16) : fixed 223 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (16+j.val) (68628761147554671595893840623709781315675584845752402427983157986526075354017412823311728955388665856 >>> (21*j.val))=true) i)
private theorem b223_32 (i : Fin 16) : fixed 223 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (32+j.val) (123856216432890047293833189032315849550660920848865520252549897668097482627484618929790450398318837764 >>> (21*j.val))=true) i)
private theorem b223_48 (i : Fin 16) : fixed 223 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (48+j.val) (137801066594186083920772219109459347970429492129760431510958939584336793065681616966519298784541278256 >>> (21*j.val))=true) i)
private theorem b223_64 (i : Fin 16) : fixed 223 (64+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (64+j.val) (21838946822980841347856646724654625558147536809805776673042859527475835338855335311084552742882279424 >>> (21*j.val))=true) i)
private theorem b223_80 (i : Fin 16) : fixed 223 (80+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (80+j.val) (56701476306904981915635796310577222915883814628552646845593632718626073809350515619731267815464837129 >>> (21*j.val))=true) i)
private theorem b223_96 (i : Fin 16) : fixed 223 (96+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (96+j.val) (126760758322524478236745793046671545789741077392146382663035059163530702468315087718102625105706532868 >>> (21*j.val))=true) i)
private theorem b223_112 (i : Fin 16) : fixed 223 (112+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (112+j.val) (126830186601476129342655153744971542176802797456059548272192787739839789368211762248118656026567704625 >>> (21*j.val))=true) i)
private theorem b223_128 (i : Fin 16) : fixed 223 (128+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (128+j.val) (23855756889831043335239917557448833474050248373231470097734196923950882129058936292759096639709323264 >>> (21*j.val))=true) i)
private theorem b223_144 (i : Fin 16) : fixed 223 (144+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (144+j.val) (68455700227269217654036041507224754545840603125192978353542660613858418434461598872087755869523092496 >>> (21*j.val))=true) i)
private theorem b223_160 (i : Fin 16) : fixed 223 (160+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (160+j.val) (134040640171136765786467618425823400471108584213522574900923342678260570614074323855214622526916281364 >>> (21*j.val))=true) i)
private theorem b223_176 (i : Fin 16) : fixed 223 (176+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (176+j.val) (128847004669980538126019256129833402745512419021865780936047431046400170599758419555813782782217887792 >>> (21*j.val))=true) i)
private theorem b223_192 (i : Fin 16) : fixed 223 (192+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (192+j.val) (56701476306904981915635796310577222915883814628552766513299377569960679237657849270564112925004148736 >>> (21*j.val))=true) i)
private theorem b223_208 (i : Fin 16) : fixed 223 (208+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (208+j.val) (68731488780958260797950107291617444993976854176239060186181244208960861959038431328445326932098229763 >>> (21*j.val))=true) i)
private theorem b223_224 (i : Fin 16) : fixed 223 (224+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (224+j.val) (64904066272289811231164577584004992510615001337060669349745937604563777012256588324818889002198251012 >>> (21*j.val))=true) i)
private theorem b223_240 (i : Fin 16) : fixed 223 (240+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (240+j.val) (69825382749709181859337721257726741204834093566451821047781085180717352119840724058786525432175865862 >>> (21*j.val))=true) i)
private theorem b223_256 (i : Fin 16) : fixed 223 (256+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (256+j.val) (34860160025050202548746585618682348216428578413420734474264899469309182011620792629951780668143845380 >>> (21*j.val))=true) i)
private theorem b223_272 (i : Fin 16) : fixed 223 (272+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (272+j.val) (86229559374008754001667275154004709457471051505371162068485480171958771741600915682001656870544098324 >>> (21*j.val))=true) i)
private theorem b223_288 (i : Fin 16) : fixed 223 (288+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (288+j.val) (86570475704410373150870628345161010747070570208415616601314678915826611960790811953538084390759843844 >>> (21*j.val))=true) i)
private theorem b223_304 (i : Fin 16) : fixed 223 (304+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (304+j.val) (139851405491183524029131708944493430791028611689754163346815986878111942760301655010500382633412280372 >>> (21*j.val))=true) i)
private theorem b223_320 (i : Fin 16) : fixed 223 (320+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (320+j.val) (126760758322524478236745793046671545789741077392146620528553963412283993495159894228035306751380181032 >>> (21*j.val))=true) i)
private theorem b223_336 (i : Fin 16) : fixed 223 (336+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (336+j.val) (64904066272289811231164577584004992510615001337060797137515443534956514659340858245461247918138893352 >>> (21*j.val))=true) i)
private theorem b223_352 (i : Fin 16) : fixed 223 (352+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (352+j.val) (134963390748380652729877144791890948425544149513921474327343026240486608399433668228279513002860005892 >>> (21*j.val))=true) i)
private theorem b223_368 (i : Fin 16) : fixed 223 (368+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (368+j.val) (139884713554918433875321179210838302881924860278836021521634637498040487568698528366007371788867293230 >>> (21*j.val))=true) i)
private theorem b223_384 (i : Fin 16) : fixed 223 (384+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (384+j.val) (32777912149345249003850598910079588905154134596847357409398106896528160363045253420482537626277511216 >>> (21*j.val))=true) i)
private theorem b223_400 (i : Fin 16) : fixed 223 (400+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (400+j.val) (69824780787244851092506256184150088391689863758653289562371968131286654732009741643635393321149997104 >>> (21*j.val))=true) i)
private theorem b223_416 (i : Fin 16) : fixed 223 (416+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (416+j.val) (120199456830165442354615475778309215822221627235535376684281213067085771988270140992576650392249057332 >>> (21*j.val))=true) i)
private theorem b223_432 (i : Fin 16) : fixed 223 (432+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (432+j.val) (139953532420044030200098389847096461553508567302036499575258056639096852731569594799029468182892707894 >>> (21*j.val))=true) i)
private theorem b223_448 (i : Fin 16) : fixed 223 (448+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (448+j.val) (126830186601476129342655153744971542176802797456059828974373730472742506011555304300829750603083382840 >>> (21*j.val))=true) i)
private theorem b223_464 (i : Fin 16) : fixed 223 (464+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (464+j.val) (69825382749709181859337721257726741204834093566451978800298190117431980418194046325113761671407280135 >>> (21*j.val))=true) i)
private theorem b223_480 (i : Fin 16) : fixed 223 (480+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (480+j.val) (139884713554918433875321179210838302881924860278836074046669503210745963836605352199304280917672181820 >>> (21*j.val))=true) i)
private theorem b223_496 (i : Fin 16) : fixed 223 (496+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 223 (496+j.val) (139954142553064137816632916840581722359211625425580461410253073663693541809073074925267501636806213686 >>> (21*j.val))=true) i)
theorem byMask223 (k : ℕ) (hk : k < 512) : fixed 223 k := by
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
            simpa only [Nat.zero_add] using b223_0 ⟨k,by omega⟩
          ·
            have he : 16+(k-16)=k := by omega
            simpa only [he] using b223_16 ⟨k-16,by omega⟩
        ·
          by_cases h48 : k < 48
          ·
            have he : 32+(k-32)=k := by omega
            simpa only [he] using b223_32 ⟨k-32,by omega⟩
          ·
            have he : 48+(k-48)=k := by omega
            simpa only [he] using b223_48 ⟨k-48,by omega⟩
      ·
        by_cases h96 : k < 96
        ·
          by_cases h80 : k < 80
          ·
            have he : 64+(k-64)=k := by omega
            simpa only [he] using b223_64 ⟨k-64,by omega⟩
          ·
            have he : 80+(k-80)=k := by omega
            simpa only [he] using b223_80 ⟨k-80,by omega⟩
        ·
          by_cases h112 : k < 112
          ·
            have he : 96+(k-96)=k := by omega
            simpa only [he] using b223_96 ⟨k-96,by omega⟩
          ·
            have he : 112+(k-112)=k := by omega
            simpa only [he] using b223_112 ⟨k-112,by omega⟩
    ·
      by_cases h192 : k < 192
      ·
        by_cases h160 : k < 160
        ·
          by_cases h144 : k < 144
          ·
            have he : 128+(k-128)=k := by omega
            simpa only [he] using b223_128 ⟨k-128,by omega⟩
          ·
            have he : 144+(k-144)=k := by omega
            simpa only [he] using b223_144 ⟨k-144,by omega⟩
        ·
          by_cases h176 : k < 176
          ·
            have he : 160+(k-160)=k := by omega
            simpa only [he] using b223_160 ⟨k-160,by omega⟩
          ·
            have he : 176+(k-176)=k := by omega
            simpa only [he] using b223_176 ⟨k-176,by omega⟩
      ·
        by_cases h224 : k < 224
        ·
          by_cases h208 : k < 208
          ·
            have he : 192+(k-192)=k := by omega
            simpa only [he] using b223_192 ⟨k-192,by omega⟩
          ·
            have he : 208+(k-208)=k := by omega
            simpa only [he] using b223_208 ⟨k-208,by omega⟩
        ·
          by_cases h240 : k < 240
          ·
            have he : 224+(k-224)=k := by omega
            simpa only [he] using b223_224 ⟨k-224,by omega⟩
          ·
            have he : 240+(k-240)=k := by omega
            simpa only [he] using b223_240 ⟨k-240,by omega⟩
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
            simpa only [he] using b223_256 ⟨k-256,by omega⟩
          ·
            have he : 272+(k-272)=k := by omega
            simpa only [he] using b223_272 ⟨k-272,by omega⟩
        ·
          by_cases h304 : k < 304
          ·
            have he : 288+(k-288)=k := by omega
            simpa only [he] using b223_288 ⟨k-288,by omega⟩
          ·
            have he : 304+(k-304)=k := by omega
            simpa only [he] using b223_304 ⟨k-304,by omega⟩
      ·
        by_cases h352 : k < 352
        ·
          by_cases h336 : k < 336
          ·
            have he : 320+(k-320)=k := by omega
            simpa only [he] using b223_320 ⟨k-320,by omega⟩
          ·
            have he : 336+(k-336)=k := by omega
            simpa only [he] using b223_336 ⟨k-336,by omega⟩
        ·
          by_cases h368 : k < 368
          ·
            have he : 352+(k-352)=k := by omega
            simpa only [he] using b223_352 ⟨k-352,by omega⟩
          ·
            have he : 368+(k-368)=k := by omega
            simpa only [he] using b223_368 ⟨k-368,by omega⟩
    ·
      by_cases h448 : k < 448
      ·
        by_cases h416 : k < 416
        ·
          by_cases h400 : k < 400
          ·
            have he : 384+(k-384)=k := by omega
            simpa only [he] using b223_384 ⟨k-384,by omega⟩
          ·
            have he : 400+(k-400)=k := by omega
            simpa only [he] using b223_400 ⟨k-400,by omega⟩
        ·
          by_cases h432 : k < 432
          ·
            have he : 416+(k-416)=k := by omega
            simpa only [he] using b223_416 ⟨k-416,by omega⟩
          ·
            have he : 432+(k-432)=k := by omega
            simpa only [he] using b223_432 ⟨k-432,by omega⟩
      ·
        by_cases h480 : k < 480
        ·
          by_cases h464 : k < 464
          ·
            have he : 448+(k-448)=k := by omega
            simpa only [he] using b223_448 ⟨k-448,by omega⟩
          ·
            have he : 464+(k-464)=k := by omega
            simpa only [he] using b223_464 ⟨k-464,by omega⟩
        ·
          by_cases h496 : k < 496
          ·
            have he : 480+(k-480)=k := by omega
            simpa only [he] using b223_480 ⟨k-480,by omega⟩
          ·
            have he : 496+(k-496)=k := by omega
            simpa only [he] using b223_496 ⟨k-496,by omega⟩
end Sun34.Cube
