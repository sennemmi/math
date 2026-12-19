import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b240_0 (i : Fin 8) : fixed 240 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 240 (0+j.val) (78006546294606221287421640704 >>> (12*j.val))=true) i)
theorem byMask240 (k : ℕ) (hk : k < 8) : fixed 240 k := by
  simpa only [Nat.zero_add] using b240_0 ⟨k,by omega⟩
private theorem b241_0 (i : Fin 16) : fixed 241 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 241 (0+j.val) (1597820627919019165930752047648369295647154420819092437214770973890314240 >>> (15*j.val))=true) i)
private theorem b241_16 (i : Fin 16) : fixed 241 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 241 (16+j.val) (1639588013521310486780625528053045966666665123372785189308329225919668352 >>> (15*j.val))=true) i)
private theorem b241_32 (i : Fin 16) : fixed 241 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 241 (32+j.val) (1315205308336440267865881707590748394974444551442145128476694275665709056 >>> (15*j.val))=true) i)
private theorem b241_48 (i : Fin 16) : fixed 241 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 241 (48+j.val) (1763819875697789344654105427338961885266113341651669913891333734412618758 >>> (15*j.val))=true) i)
theorem byMask241 (k : ℕ) (hk : k < 64) : fixed 241 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b241_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b241_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b241_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b241_48 ⟨k-48,by omega⟩
private theorem b242_0 (i : Fin 16) : fixed 242 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 242 (0+j.val) (417219578009233575902006824921972271114597427315681215352632199195131904 >>> (15*j.val))=true) i)
private theorem b242_16 (i : Fin 16) : fixed 242 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 242 (16+j.val) (857533603781824267853029685424491521211482843986469704779774120224621584 >>> (15*j.val))=true) i)
private theorem b242_32 (i : Fin 16) : fixed 242 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 242 (32+j.val) (1686599175379436855202736505159481135310169545032608742658157137520510976 >>> (15*j.val))=true) i)
private theorem b242_48 (i : Fin 16) : fixed 242 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 242 (48+j.val) (1742682632818833365819685082840519384739731345544528229340822114370379782 >>> (15*j.val))=true) i)
theorem byMask242 (k : ℕ) (hk : k < 64) : fixed 242 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b242_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b242_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b242_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b242_48 ⟨k-48,by omega⟩
private theorem b243_0 (i : Fin 16) : fixed 243 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 243 (0+j.val) (443038096872474141433078249563521851673487845299496917318458421723341617731951860645888 >>> (18*j.val))=true) i)
private theorem b243_16 (i : Fin 16) : fixed 243 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 243 (16+j.val) (489605384461664824093245903261241945723431043727085783311783926484022413179741914267666 >>> (18*j.val))=true) i)
private theorem b243_32 (i : Fin 16) : fixed 243 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 243 (32+j.val) (349801254589630938965547211854950575487763152120637044929909269692094685435289110200320 >>> (18*j.val))=true) i)
private theorem b243_48 (i : Fin 16) : fixed 243 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 243 (48+j.val) (489673681679921012103417872801883714682118116412165730788005340672249033703719425474608 >>> (18*j.val))=true) i)
theorem byMask243 (k : ℕ) (hk : k < 64) : fixed 243 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b243_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b243_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b243_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b243_48 ⟨k-48,by omega⟩
private theorem b244_0 (i : Fin 16) : fixed 244 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 244 (0+j.val) (1570673199829192223114602998340198097988975034237105307272664174878261248 >>> (15*j.val))=true) i)
private theorem b244_16 (i : Fin 16) : fixed 244 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 244 (16+j.val) (688416214999394444198398720462213860390059969020556072435867617757503616 >>> (15*j.val))=true) i)
private theorem b244_32 (i : Fin 16) : fixed 244 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 244 (32+j.val) (1124965143180622503387638323995440676549458493589725349887140057714786592 >>> (15*j.val))=true) i)
private theorem b244_48 (i : Fin 16) : fixed 244 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 244 (48+j.val) (1573592150505781663256976830885934205178228806425178187152854887739981878 >>> (15*j.val))=true) i)
theorem byMask244 (k : ℕ) (hk : k < 64) : fixed 244 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b244_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b244_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b244_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b244_48 ⟨k-48,by omega⟩
private theorem b245_0 (i : Fin 16) : fixed 245 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 245 (0+j.val) (116590043196151340943000531224391477668870424196982683369413979867267638605055955042304 >>> (18*j.val))=true) i)
private theorem b245_16 (i : Fin 16) : fixed 245 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 245 (16+j.val) (461398753719240191261092325246518030511377419106739849517941555977450463610956075761682 >>> (18*j.val))=true) i)
private theorem b245_32 (i : Fin 16) : fixed 245 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 245 (32+j.val) (315804578559995179777370796057188315287474468693250237628996859679233412089650490916896 >>> (18*j.val))=true) i)
private theorem b245_48 (i : Fin 16) : fixed 245 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 245 (48+j.val) (442076896896894369419383228290252530953663853287006966525988458381271170700894159790086 >>> (18*j.val))=true) i)
theorem byMask245 (k : ℕ) (hk : k < 64) : fixed 245 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b245_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b245_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b245_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b245_48 ⟨k-48,by omega⟩
private theorem b246_0 (i : Fin 16) : fixed 246 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 246 (0+j.val) (442957379592954258504359136374716976141140390784727303751079294891828505018019405365248 >>> (18*j.val))=true) i)
private theorem b246_16 (i : Fin 16) : fixed 246 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 246 (16+j.val) (57422186384358350984314134477131706643330430274056655320678159881176435101904988012562 >>> (18*j.val))=true) i)
private theorem b246_32 (i : Fin 16) : fixed 246 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 246 (32+j.val) (365312506847553477321602376471264485383073651350623428959766745651421461499885434191904 >>> (18*j.val))=true) i)
private theorem b246_48 (i : Fin 16) : fixed 246 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 246 (48+j.val) (61315039017915368154116664384568312393027363604179022676306338929307114601530005323782 >>> (18*j.val))=true) i)
theorem byMask246 (k : ℕ) (hk : k < 64) : fixed 246 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b246_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b246_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b246_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b246_48 ⟨k-48,by omega⟩
private theorem b247_0 (i : Fin 16) : fixed 247 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (0+j.val) (124677147145163487633400010346845524269645313212284806510769770825271425082527167275843777540976017408 >>> (21*j.val))=true) i)
private theorem b247_16 (i : Fin 16) : fixed 247 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (16+j.val) (122500932012367305702538944305636870634126688763434464338805616944660715945934076213863086396142518402 >>> (21*j.val))=true) i)
private theorem b247_32 (i : Fin 16) : fixed 247 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (32+j.val) (102825929899141306463381396658751671046591287748674069898867909915809626281794168457500431403173675264 >>> (21*j.val))=true) i)
private theorem b247_48 (i : Fin 16) : fixed 247 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (48+j.val) (137801057207805981425199500874909565590362951825402788452727590241270358723672262830691492870449791024 >>> (21*j.val))=true) i)
private theorem b247_64 (i : Fin 16) : fixed 247 (64+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (64+j.val) (21629656724379722305572247140431357724689674097346881474062885883709969900858820341210138496783613961 >>> (21*j.val))=true) i)
private theorem b247_80 (i : Fin 16) : fixed 247 (80+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (80+j.val) (125525089304328669641250313767185031163992219227124435550368121002739000143185441948881004792918605954 >>> (21*j.val))=true) i)
private theorem b247_96 (i : Fin 16) : fixed 247 (96+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (96+j.val) (91078068097837772160557509162212222742260687163033986706204291207668062741414893502005926252396019977 >>> (21*j.val))=true) i)
private theorem b247_112 (i : Fin 16) : fixed 247 (112+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (112+j.val) (126620896274703695864016689152866816546988243840302002088990152438677723778211036840118876346145865742 >>> (21*j.val))=true) i)
private theorem b247_128 (i : Fin 16) : fixed 247 (128+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (128+j.val) (33386195081940828474503415362433115453946777924111655880554370863805682661255761099098750973152067714 >>> (21*j.val))=true) i)
private theorem b247_144 (i : Fin 16) : fixed 247 (144+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (144+j.val) (51137652465268991864802972676382186800931242381509495635473039012615669792034979519178149802598211714 >>> (21*j.val))=true) i)
private theorem b247_160 (i : Fin 16) : fixed 247 (160+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (160+j.val) (103360268783534674241901560640213485184571803594440193822049823136695131269759119495377122988319711488 >>> (21*j.val))=true) i)
private theorem b247_176 (i : Fin 16) : fixed 247 (176+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (176+j.val) (138377440234371099368212444000536189208456351014612390031557630586784866855525887993545329339694317746 >>> (21*j.val))=true) i)
private theorem b247_192 (i : Fin 16) : fixed 247 (192+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (192+j.val) (125525089304328669641250313767185031163992219227124673733092137796343336799766250406326784954923483352 >>> (21*j.val))=true) i)
private theorem b247_208 (i : Fin 16) : fixed 247 (208+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (208+j.val) (129882928288496933559633208292760543065408717110911563916962282316683005268492894274445980985534296194 >>> (21*j.val))=true) i)
private theorem b247_224 (i : Fin 16) : fixed 247 (224+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (224+j.val) (138640367013943916769072141548267241835865911163403135428733934545629315510365964689462400315239313632 >>> (21*j.val))=true) i)
private theorem b247_240 (i : Fin 16) : fixed 247 (240+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (240+j.val) (138649044465426367288609000540941548508021363448091720159177779821417041993043662030172660566572859614 >>> (21*j.val))=true) i)
private theorem b247_256 (i : Fin 16) : fixed 247 (256+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (256+j.val) (27371593512622680302410749594816779157857965696845146803643216210703756543937901564713315579195425024 >>> (21*j.val))=true) i)
private theorem b247_272 (i : Fin 16) : fixed 247 (272+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (272+j.val) (132070738043110506267563399415384231137601612112924225232908408047829356327174373016788117125147009280 >>> (21*j.val))=true) i)
private theorem b247_288 (i : Fin 16) : fixed 247 (288+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (288+j.val) (104187561794030927690735843433542666080609085816158436099683049299893056718898616429117548134148489504 >>> (21*j.val))=true) i)
private theorem b247_304 (i : Fin 16) : fixed 247 (304+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (304+j.val) (132362841007580176844557237143749230703439233767509612911397417263447662150163093381625837463501668656 >>> (21*j.val))=true) i)
private theorem b247_320 (i : Fin 16) : fixed 247 (320+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (320+j.val) (91078068097837772160557509162212222742260687163034188377891808520133120727016008816326288161849475392 >>> (21*j.val))=true) i)
private theorem b247_336 (i : Fin 16) : fixed 247 (336+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (336+j.val) (138640367013943916769072141548267241835865911163403058692404887364535644048985453108077412678664200325 >>> (21*j.val))=true) i)
private theorem b247_352 (i : Fin 16) : fixed 247 (352+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (352+j.val) (104193295432859677565888005473114812454745382653111061271405679775693831737162171747532897094247534853 >>> (21*j.val))=true) i)
private theorem b247_368 (i : Fin 16) : fixed 247 (368+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (368+j.val) (104201974497857743623506446782809020301151079965430532579473783029390834251025292974686260237956481350 >>> (21*j.val))=true) i)
private theorem b247_384 (i : Fin 16) : fixed 247 (384+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (384+j.val) (109120024679762792729436409101119768399000652871113468652612709738246700537828361039568408548388372528 >>> (21*j.val))=true) i)
private theorem b247_400 (i : Fin 16) : fixed 247 (400+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (400+j.val) (118963787598083875370970132261044391016510752140544006024917803040065899080072382526823848221445980338 >>> (21*j.val))=true) i)
private theorem b247_416 (i : Fin 16) : fixed 247 (416+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (416+j.val) (104201372136133592110946285869826676710216333051111164633038924058670625730077640121864018031831286064 >>> (21*j.val))=true) i)
private theorem b247_432 (i : Fin 16) : fixed 247 (432+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (432+j.val) (120059549814012126068303330191925826309616517892998733007288448403457880389355184852542909053513957430 >>> (21*j.val))=true) i)
private theorem b247_448 (i : Fin 16) : fixed 247 (448+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (448+j.val) (126620896274703695864016689152866816546988243840302078746641742398864151585415133770492332942892466183 >>> (21*j.val))=true) i)
private theorem b247_464 (i : Fin 16) : fixed 247 (464+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (464+j.val) (138649044465426367288609000540941548508021363448091772047303440078229014437861612144880385616846749882 >>> (21*j.val))=true) i)
private theorem b247_480 (i : Fin 16) : fixed 247 (480+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (480+j.val) (104201974497857743623506446782809020301151079965430607848453966991713979140748906442963824287747539207 >>> (21*j.val))=true) i)
private theorem b247_496 (i : Fin 16) : fixed 247 (496+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 247 (496+j.val) (139744806337345691708421859977242084653707307128065570025044997426603874382703797051954857069013303359 >>> (21*j.val))=true) i)
theorem byMask247 (k : ℕ) (hk : k < 512) : fixed 247 k := by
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
            simpa only [Nat.zero_add] using b247_0 ⟨k,by omega⟩
          ·
            have he : 16+(k-16)=k := by omega
            simpa only [he] using b247_16 ⟨k-16,by omega⟩
        ·
          by_cases h48 : k < 48
          ·
            have he : 32+(k-32)=k := by omega
            simpa only [he] using b247_32 ⟨k-32,by omega⟩
          ·
            have he : 48+(k-48)=k := by omega
            simpa only [he] using b247_48 ⟨k-48,by omega⟩
      ·
        by_cases h96 : k < 96
        ·
          by_cases h80 : k < 80
          ·
            have he : 64+(k-64)=k := by omega
            simpa only [he] using b247_64 ⟨k-64,by omega⟩
          ·
            have he : 80+(k-80)=k := by omega
            simpa only [he] using b247_80 ⟨k-80,by omega⟩
        ·
          by_cases h112 : k < 112
          ·
            have he : 96+(k-96)=k := by omega
            simpa only [he] using b247_96 ⟨k-96,by omega⟩
          ·
            have he : 112+(k-112)=k := by omega
            simpa only [he] using b247_112 ⟨k-112,by omega⟩
    ·
      by_cases h192 : k < 192
      ·
        by_cases h160 : k < 160
        ·
          by_cases h144 : k < 144
          ·
            have he : 128+(k-128)=k := by omega
            simpa only [he] using b247_128 ⟨k-128,by omega⟩
          ·
            have he : 144+(k-144)=k := by omega
            simpa only [he] using b247_144 ⟨k-144,by omega⟩
        ·
          by_cases h176 : k < 176
          ·
            have he : 160+(k-160)=k := by omega
            simpa only [he] using b247_160 ⟨k-160,by omega⟩
          ·
            have he : 176+(k-176)=k := by omega
            simpa only [he] using b247_176 ⟨k-176,by omega⟩
      ·
        by_cases h224 : k < 224
        ·
          by_cases h208 : k < 208
          ·
            have he : 192+(k-192)=k := by omega
            simpa only [he] using b247_192 ⟨k-192,by omega⟩
          ·
            have he : 208+(k-208)=k := by omega
            simpa only [he] using b247_208 ⟨k-208,by omega⟩
        ·
          by_cases h240 : k < 240
          ·
            have he : 224+(k-224)=k := by omega
            simpa only [he] using b247_224 ⟨k-224,by omega⟩
          ·
            have he : 240+(k-240)=k := by omega
            simpa only [he] using b247_240 ⟨k-240,by omega⟩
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
            simpa only [he] using b247_256 ⟨k-256,by omega⟩
          ·
            have he : 272+(k-272)=k := by omega
            simpa only [he] using b247_272 ⟨k-272,by omega⟩
        ·
          by_cases h304 : k < 304
          ·
            have he : 288+(k-288)=k := by omega
            simpa only [he] using b247_288 ⟨k-288,by omega⟩
          ·
            have he : 304+(k-304)=k := by omega
            simpa only [he] using b247_304 ⟨k-304,by omega⟩
      ·
        by_cases h352 : k < 352
        ·
          by_cases h336 : k < 336
          ·
            have he : 320+(k-320)=k := by omega
            simpa only [he] using b247_320 ⟨k-320,by omega⟩
          ·
            have he : 336+(k-336)=k := by omega
            simpa only [he] using b247_336 ⟨k-336,by omega⟩
        ·
          by_cases h368 : k < 368
          ·
            have he : 352+(k-352)=k := by omega
            simpa only [he] using b247_352 ⟨k-352,by omega⟩
          ·
            have he : 368+(k-368)=k := by omega
            simpa only [he] using b247_368 ⟨k-368,by omega⟩
    ·
      by_cases h448 : k < 448
      ·
        by_cases h416 : k < 416
        ·
          by_cases h400 : k < 400
          ·
            have he : 384+(k-384)=k := by omega
            simpa only [he] using b247_384 ⟨k-384,by omega⟩
          ·
            have he : 400+(k-400)=k := by omega
            simpa only [he] using b247_400 ⟨k-400,by omega⟩
        ·
          by_cases h432 : k < 432
          ·
            have he : 416+(k-416)=k := by omega
            simpa only [he] using b247_416 ⟨k-416,by omega⟩
          ·
            have he : 432+(k-432)=k := by omega
            simpa only [he] using b247_432 ⟨k-432,by omega⟩
      ·
        by_cases h480 : k < 480
        ·
          by_cases h464 : k < 464
          ·
            have he : 448+(k-448)=k := by omega
            simpa only [he] using b247_448 ⟨k-448,by omega⟩
          ·
            have he : 464+(k-464)=k := by omega
            simpa only [he] using b247_464 ⟨k-464,by omega⟩
        ·
          by_cases h496 : k < 496
          ·
            have he : 480+(k-480)=k := by omega
            simpa only [he] using b247_480 ⟨k-480,by omega⟩
          ·
            have he : 496+(k-496)=k := by omega
            simpa only [he] using b247_496 ⟨k-496,by omega⟩
private theorem b248_0 (i : Fin 16) : fixed 248 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 248 (0+j.val) (199778906609306600432824907063527538110612918197421173961235408806477824 >>> (15*j.val))=true) i)
private theorem b248_16 (i : Fin 16) : fixed 248 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 248 (16+j.val) (96573772391593693878562134458309642544010767412112194690689552561210384 >>> (15*j.val))=true) i)
private theorem b248_32 (i : Fin 16) : fixed 248 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 248 (32+j.val) (164730102193550142512490407837489382044429656745206885122403939132637472 >>> (15*j.val))=true) i)
private theorem b248_48 (i : Fin 16) : fixed 248 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 248 (48+j.val) (220808583222213837043789916119840772908632198982479027835825161337340294 >>> (15*j.val))=true) i)
theorem byMask248 (k : ℕ) (hk : k < 64) : fixed 248 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b248_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b248_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b248_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b248_48 ⟨k-48,by omega⟩
private theorem b249_0 (i : Fin 16) : fixed 249 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 249 (0+j.val) (116590043199317521824541315780389775782084664938749627993064020633404274411291105558528 >>> (18*j.val))=true) i)
private theorem b249_16 (i : Fin 16) : fixed 249 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 249 (16+j.val) (435634904113127556910668486009255618367286002915088525614130276039280548304490156523538 >>> (18*j.val))=true) i)
private theorem b249_32 (i : Fin 16) : fixed 249 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 249 (32+j.val) (474101741101816046836956224245290552296988834189617002205123951440933748687899327856672 >>> (18*j.val))=true) i)
private theorem b249_48 (i : Fin 16) : fixed 249 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 249 (48+j.val) (436127450721507107496390850833099661677997822048603455617007271732288638059814676094982 >>> (18*j.val))=true) i)
theorem byMask249 (k : ℕ) (hk : k < 64) : fixed 249 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b249_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b249_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b249_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b249_48 ⟨k-48,by omega⟩
private theorem b250_0 (i : Fin 16) : fixed 250 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 250 (0+j.val) (442957379596120439385899920930715274254354631526494248374729335657965140824254555881472 >>> (18*j.val))=true) i)
private theorem b250_16 (i : Fin 16) : fixed 250 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 250 (16+j.val) (241270075140756571078062899711126897684841545514392986166478730772407183395859382927378 >>> (18*j.val))=true) i)
private theorem b250_32 (i : Fin 16) : fixed 250 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 250 (32+j.val) (39581552942053675546394177199984510126414043168205607227331230495955974053763559587872 >>> (18*j.val))=true) i)
private theorem b250_48 (i : Fin 16) : fixed 250 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 250 (48+j.val) (55365592835484597335361375123588559370888714383138757014571457603766605424301799309318 >>> (18*j.val))=true) i)
theorem byMask250 (k : ℕ) (hk : k < 64) : fixed 250 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b250_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b250_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b250_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b250_48 ⟨k-48,by omega⟩
private theorem b251_0 (i : Fin 16) : fixed 251 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (0+j.val) (32809776718704242444204668522474152545533892422258914988914856699553101823673192833973008202268147712 >>> (21*j.val))=true) i)
private theorem b251_16 (i : Fin 16) : fixed 251 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (16+j.val) (15327559291739064028197268192915437937620595875130296971839651057953884954790147665152176588343738512 >>> (21*j.val))=true) i)
private theorem b251_32 (i : Fin 16) : fixed 251 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (32+j.val) (133444176618010785804090217325334653567621749385479572667177333971933002888203877436398907222874128640 >>> (21*j.val))=true) i)
private theorem b251_48 (i : Fin 16) : fixed 251 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (48+j.val) (137801057207812943201851665481359496648494675529188521911762807144231567664608694585121079573849767942 >>> (21*j.val))=true) i)
private theorem b251_64 (i : Fin 16) : fixed 251 (64+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (64+j.val) (19955006385629630629907445303352502024713265108993930523042834562023012586208278151117129022238097417 >>> (21*j.val))=true) i)
private theorem b251_80 (i : Fin 16) : fixed 251 (80+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (80+j.val) (32941976530127439455374570580916073632705056172333230113508937407788725095472480873641593694620778640 >>> (21*j.val))=true) i)
private theorem b251_96 (i : Fin 16) : fixed 251 (96+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (96+j.val) (28636098882869202155851816570699697341965376006090569453077851568681566317000269723321277052481437961 >>> (21*j.val))=true) i)
private theorem b251_112 (i : Fin 16) : fixed 251 (112+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (112+j.val) (33078911213567563096913385201094771787070625979739010724604056924576564037427071130892150643030949937 >>> (21*j.val))=true) i)
private theorem b251_128 (i : Fin 16) : fixed 251 (128+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (128+j.val) (124772687868614853672643381241458069042383221865410688525820510486359790477698035698834309420899369104 >>> (21*j.val))=true) i)
private theorem b251_144 (i : Fin 16) : fixed 251 (144+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (144+j.val) (126975582931930386359395049786164064138647900394576804677946566530520026876572917071336679121598088336 >>> (21*j.val))=true) i)
private theorem b251_160 (i : Fin 16) : fixed 251 (160+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (160+j.val) (133502383567591362408516099839520547286295870681140983878562175148862699039867171553084066219422713088 >>> (21*j.val))=true) i)
private theorem b251_176 (i : Fin 16) : fixed 251 (176+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (176+j.val) (137896642673249097138653365874517936208892651238204224488095754170725725923913313424210951729582375062 >>> (21*j.val))=true) i)
private theorem b251_192 (i : Fin 16) : fixed 251 (192+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (192+j.val) (32941976530127439455374570580916073632705056172332937592431585631291763957298222894745463175761625283 >>> (21*j.val))=true) i)
private theorem b251_208 (i : Fin 16) : fixed 251 (208+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (208+j.val) (67924107584253905633314860106785387976705998084474569793516401342953636670401375886524218904712840848 >>> (21*j.val))=true) i)
private theorem b251_224 (i : Fin 16) : fixed 251 (224+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (224+j.val) (137923609522408748869073996656308670631060320243131704477823645414436843052058026697927946896338323140 >>> (21*j.val))=true) i)
private theorem b251_240 (i : Fin 16) : fixed 251 (240+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (240+j.val) (137933221468682368535933857503288124704371385493370365102296222712557365840870086319634732679637238003 >>> (21*j.val))=true) i)
private theorem b251_256 (i : Fin 16) : fixed 251 (256+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (256+j.val) (72349725421133128630316520880647498894711999114571088197207869151132696661076552590015925908312948992 >>> (21*j.val))=true) i)
private theorem b251_272 (i : Fin 16) : fixed 251 (272+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (272+j.val) (85422183262527927111227918633592539857720582204120290311279384157223914184224715811604606903208969472 >>> (21*j.val))=true) i)
private theorem b251_288 (i : Fin 16) : fixed 251 (288+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (288+j.val) (133614305770285549212312958150920260724993275543462584843645863058229465605583871667464153384983988484 >>> (21*j.val))=true) i)
private theorem b251_304 (i : Fin 16) : fixed 251 (304+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (304+j.val) (85473631236544173333802791988727475857168996261833176628341256484620369849387437522385399664663003398 >>> (21*j.val))=true) i)
private theorem b251_320 (i : Fin 16) : fixed 251 (320+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (320+j.val) (28636098882869202155851816570699697341965376006090732744170993033188251555280773206025101568832078144 >>> (21*j.val))=true) i)
private theorem b251_336 (i : Fin 16) : fixed 251 (336+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (336+j.val) (137923609522408748869073996656308670631060320243131832984886274952006150704009433009451400641793655976 >>> (21*j.val))=true) i)
private theorem b251_352 (i : Fin 16) : fixed 251 (352+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (352+j.val) (133617726216690326507592274960789167236800588278550127543248346246423243266652302603597490534009015080 >>> (21*j.val))=true) i)
private theorem b251_368 (i : Fin 16) : fixed 251 (368+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (368+j.val) (133627345935814696252896298930514728208362796971496459138385308413243933266295806061381671692302713200 >>> (21*j.val))=true) i)
private theorem b251_384 (i : Fin 16) : fixed 251 (384+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (384+j.val) (30893971712019402263976562469928189640848753228122469228966521254015606448545887857126300810672799750 >>> (21*j.val))=true) i)
private theorem b251_400 (i : Fin 16) : fixed 251 (400+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (400+j.val) (118247965285561163861906244832691268668482131360254035334134934137996756750310696149364822832826220694 >>> (21*j.val))=true) i)
private theorem b251_416 (i : Fin 16) : fixed 251 (416+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (416+j.val) (133626737414090815301564098768799511825920480625723173980527667296816775313221660685873460722078515462 >>> (21*j.val))=true) i)
private theorem b251_432 (i : Fin 16) : fixed 251 (432+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (432+j.val) (118384935179338720387168176845096128213242525842209147541296774275052963331428207541658852976662085686 >>> (21*j.val))=true) i)
private theorem b251_448 (i : Fin 16) : fixed 251 (448+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (448+j.val) (33078911213567563096913385201094771787070625979739296462089428890774053016564686134310873698729689144 >>> (21*j.val))=true) i)
private theorem b251_464 (i : Fin 16) : fixed 251 (464+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (464+j.val) (137933221468682368535933857503288124704371385493370417618587744511376428330075960131853282849192673431 >>> (21*j.val))=true) i)
private theorem b251_480 (i : Fin 16) : fixed 251 (480+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (480+j.val) (133627345935814696252896298930514728208362796971496330436462435744078165116146564890045039744220627256 >>> (21*j.val))=true) i)
private theorem b251_496 (i : Fin 16) : fixed 251 (496+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 251 (496+j.val) (138070191702672286027286706630412386557153277599214774551386308023224401507012879333961692142714421311 >>> (21*j.val))=true) i)
theorem byMask251 (k : ℕ) (hk : k < 512) : fixed 251 k := by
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
            simpa only [Nat.zero_add] using b251_0 ⟨k,by omega⟩
          ·
            have he : 16+(k-16)=k := by omega
            simpa only [he] using b251_16 ⟨k-16,by omega⟩
        ·
          by_cases h48 : k < 48
          ·
            have he : 32+(k-32)=k := by omega
            simpa only [he] using b251_32 ⟨k-32,by omega⟩
          ·
            have he : 48+(k-48)=k := by omega
            simpa only [he] using b251_48 ⟨k-48,by omega⟩
      ·
        by_cases h96 : k < 96
        ·
          by_cases h80 : k < 80
          ·
            have he : 64+(k-64)=k := by omega
            simpa only [he] using b251_64 ⟨k-64,by omega⟩
          ·
            have he : 80+(k-80)=k := by omega
            simpa only [he] using b251_80 ⟨k-80,by omega⟩
        ·
          by_cases h112 : k < 112
          ·
            have he : 96+(k-96)=k := by omega
            simpa only [he] using b251_96 ⟨k-96,by omega⟩
          ·
            have he : 112+(k-112)=k := by omega
            simpa only [he] using b251_112 ⟨k-112,by omega⟩
    ·
      by_cases h192 : k < 192
      ·
        by_cases h160 : k < 160
        ·
          by_cases h144 : k < 144
          ·
            have he : 128+(k-128)=k := by omega
            simpa only [he] using b251_128 ⟨k-128,by omega⟩
          ·
            have he : 144+(k-144)=k := by omega
            simpa only [he] using b251_144 ⟨k-144,by omega⟩
        ·
          by_cases h176 : k < 176
          ·
            have he : 160+(k-160)=k := by omega
            simpa only [he] using b251_160 ⟨k-160,by omega⟩
          ·
            have he : 176+(k-176)=k := by omega
            simpa only [he] using b251_176 ⟨k-176,by omega⟩
      ·
        by_cases h224 : k < 224
        ·
          by_cases h208 : k < 208
          ·
            have he : 192+(k-192)=k := by omega
            simpa only [he] using b251_192 ⟨k-192,by omega⟩
          ·
            have he : 208+(k-208)=k := by omega
            simpa only [he] using b251_208 ⟨k-208,by omega⟩
        ·
          by_cases h240 : k < 240
          ·
            have he : 224+(k-224)=k := by omega
            simpa only [he] using b251_224 ⟨k-224,by omega⟩
          ·
            have he : 240+(k-240)=k := by omega
            simpa only [he] using b251_240 ⟨k-240,by omega⟩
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
            simpa only [he] using b251_256 ⟨k-256,by omega⟩
          ·
            have he : 272+(k-272)=k := by omega
            simpa only [he] using b251_272 ⟨k-272,by omega⟩
        ·
          by_cases h304 : k < 304
          ·
            have he : 288+(k-288)=k := by omega
            simpa only [he] using b251_288 ⟨k-288,by omega⟩
          ·
            have he : 304+(k-304)=k := by omega
            simpa only [he] using b251_304 ⟨k-304,by omega⟩
      ·
        by_cases h352 : k < 352
        ·
          by_cases h336 : k < 336
          ·
            have he : 320+(k-320)=k := by omega
            simpa only [he] using b251_320 ⟨k-320,by omega⟩
          ·
            have he : 336+(k-336)=k := by omega
            simpa only [he] using b251_336 ⟨k-336,by omega⟩
        ·
          by_cases h368 : k < 368
          ·
            have he : 352+(k-352)=k := by omega
            simpa only [he] using b251_352 ⟨k-352,by omega⟩
          ·
            have he : 368+(k-368)=k := by omega
            simpa only [he] using b251_368 ⟨k-368,by omega⟩
    ·
      by_cases h448 : k < 448
      ·
        by_cases h416 : k < 416
        ·
          by_cases h400 : k < 400
          ·
            have he : 384+(k-384)=k := by omega
            simpa only [he] using b251_384 ⟨k-384,by omega⟩
          ·
            have he : 400+(k-400)=k := by omega
            simpa only [he] using b251_400 ⟨k-400,by omega⟩
        ·
          by_cases h432 : k < 432
          ·
            have he : 416+(k-416)=k := by omega
            simpa only [he] using b251_416 ⟨k-416,by omega⟩
          ·
            have he : 432+(k-432)=k := by omega
            simpa only [he] using b251_432 ⟨k-432,by omega⟩
      ·
        by_cases h480 : k < 480
        ·
          by_cases h464 : k < 464
          ·
            have he : 448+(k-448)=k := by omega
            simpa only [he] using b251_448 ⟨k-448,by omega⟩
          ·
            have he : 464+(k-464)=k := by omega
            simpa only [he] using b251_464 ⟨k-464,by omega⟩
        ·
          by_cases h496 : k < 496
          ·
            have he : 480+(k-480)=k := by omega
            simpa only [he] using b251_480 ⟨k-480,by omega⟩
          ·
            have he : 496+(k-496)=k := by omega
            simpa only [he] using b251_496 ⟨k-496,by omega⟩
private theorem b252_0 (i : Fin 16) : fixed 252 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 252 (0+j.val) (7028917567835143983259369549965099908235987213708540137747658904466671518661203984384 >>> (18*j.val))=true) i)
private theorem b252_16 (i : Fin 16) : fixed 252 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 252 (16+j.val) (7700506687284489468456502035111655750361485995298421973581289320080567915626719870994 >>> (18*j.val))=true) i)
private theorem b252_32 (i : Fin 16) : fixed 252 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 252 (32+j.val) (5583297165536062919451176840485948027246843173446085885359613476629680361160002767104 >>> (18*j.val))=true) i)
private theorem b252_48 (i : Fin 16) : fixed 252 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 252 (48+j.val) (7768803898416726334633002354886791902590093131959447646443879936885036395225450810416 >>> (18*j.val))=true) i)
theorem byMask252 (k : ℕ) (hk : k < 64) : fixed 252 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b252_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b252_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b252_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b252_48 ⟨k-48,by omega⟩
private theorem b253_0 (i : Fin 16) : fixed 253 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (0+j.val) (1978458794104970641197168336152333985105073320622449959880910170984248730160489179613107730650234880 >>> (21*j.val))=true) i)
private theorem b253_16 (i : Fin 16) : fixed 253 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (16+j.val) (1930598638022507887301971969212373803797860049459019325249411646269833366224876491305574886899974162 >>> (21*j.val))=true) i)
private theorem b253_32 (i : Fin 16) : fixed 253 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (32+j.val) (1636500568826143923257347447350362691563452898712290313038043767632836167775205208982111681794541572 >>> (21*j.val))=true) i)
private theorem b253_48 (i : Fin 16) : fixed 253 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (48+j.val) (2186717624065603884185090630188147565520921504402301789593837648667502123078977058125595150494228864 >>> (21*j.val))=true) i)
private theorem b253_64 (i : Fin 16) : fixed 253 (64+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (64+j.val) (122798906127765691101443554446228841721333450804818837072552745371698718341529485576395002630325141576 >>> (21*j.val))=true) i)
private theorem b253_80 (i : Fin 16) : fixed 253 (80+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (80+j.val) (54455864229876917424496174444272860929757074175146886071062862581272780082508984129991937344558600722 >>> (21*j.val))=true) i)
private theorem b253_96 (i : Fin 16) : fixed 253 (96+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (96+j.val) (88922151687309219458340284635231237493808131368957188469196757472533532653715257143308921976339302476 >>> (21*j.val))=true) i)
private theorem b253_112 (i : Fin 16) : fixed 253 (112+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (112+j.val) (124465025035255966943545870378228452864528854767116117297434080317511199694159219633387345354793443952 >>> (21*j.val))=true) i)
private theorem b253_128 (i : Fin 16) : fixed 253 (128+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (128+j.val) (35514465881590615606480780823382213202785198539336565465605119321136930345903895111905529409677819922 >>> (21*j.val))=true) i)
private theorem b253_144 (i : Fin 16) : fixed 253 (144+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (144+j.val) (53296773897742491838149032007987273806758129296095989382330095472445867249681890841819949672205656082 >>> (21*j.val))=true) i)
private theorem b253_160 (i : Fin 16) : fixed 253 (160+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (160+j.val) (36634984125827432599283677563268581811420917874526675998991451076168250998390438452348877515025557508 >>> (21*j.val))=true) i)
private theorem b253_176 (i : Fin 16) : fixed 253 (176+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (176+j.val) (37180543170319330429577446035553236783158167940140863808216981111816298422551374311754364405734728082 >>> (21*j.val))=true) i)
private theorem b253_192 (i : Fin 16) : fixed 253 (192+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (192+j.val) (54455864229876917424496174444272860929757074175146796309287665551173646364039407006594332878220296387 >>> (21*j.val))=true) i)
private theorem b253_208 (i : Fin 16) : fixed 253 (208+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (208+j.val) (54527146930538661659016557319474693884865176036329400354991594117669344285952622907004171041941227026 >>> (21*j.val))=true) i)
private theorem b253_224 (i : Fin 16) : fixed 253 (224+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (224+j.val) (54662937899648071858651281195450835219052400910727576533310335095055808238443255074686907539763497219 >>> (21*j.val))=true) i)
private theorem b253_240 (i : Fin 16) : fixed 253 (240+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (240+j.val) (54664139392919421406207618576580562278360582989903876485252245861076019300144115431038300948990528755 >>> (21*j.val))=true) i)
private theorem b253_256 (i : Fin 16) : fixed 253 (256+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (256+j.val) (70410620148940498741074290052652572474247927277213013299692573417725927188401895497447665473899464708 >>> (21*j.val))=true) i)
private theorem b253_272 (i : Fin 16) : fixed 253 (272+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (272+j.val) (54565595087826668007619395725213205726806835190327198026582946313396990094987171101372557986829445124 >>> (21*j.val))=true) i)
private theorem b253_288 (i : Fin 16) : fixed 253 (288+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (288+j.val) (89117426693857379932945660448264442920061789918754773960292225420802624136580954952451752833187842308 >>> (21*j.val))=true) i)
private theorem b253_304 (i : Fin 16) : fixed 253 (304+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (304+j.val) (72076714157088078801825380408973644677470608539444680181360933076557915205206041979475279987091728772 >>> (21*j.val))=true) i)
private theorem b253_320 (i : Fin 16) : fixed 253 (320+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (320+j.val) (88922151687309219458340284635231237493808131368957004652156976082193818738948328051430666622583459845 >>> (21*j.val))=true) i)
private theorem b253_336 (i : Fin 16) : fixed 253 (336+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (336+j.val) (54662937899648071858651281195450835219052400910727528609006125471224098520190240878439373643027337258 >>> (21*j.val))=true) i)
private theorem b253_352 (i : Fin 16) : fixed 253 (352+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (352+j.val) (89129204768941292805758670000266497646642641052875325381204776277968882727042925098807242380933335084 >>> (21*j.val))=true) i)
private theorem b253_368 (i : Fin 16) : fixed 253 (368+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (368+j.val) (89130442783728245115131485711530342739230784580291816485111151196389569933401551624411426274779618357 >>> (21*j.val))=true) i)
private theorem b253_384 (i : Fin 16) : fixed 253 (384+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (384+j.val) (124168607906216639886814346712237403812225145146283718467412855639798598783121578921366273222955262336 >>> (21*j.val))=true) i)
private theorem b253_400 (i : Fin 16) : fixed 253 (400+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (400+j.val) (54356535357249464680693328359990161085106763586417689191320564323721296817461621221040984331657437586 >>> (21*j.val))=true) i)
private theorem b253_416 (i : Fin 16) : fixed 253 (416+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (416+j.val) (89125600292867194750466655312886747930867954229569543870413605321222871881024599164442273521994852740 >>> (21*j.val))=true) i)
private theorem b253_432 (i : Fin 16) : fixed 253 (432+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (432+j.val) (124365701729752309819749486465818905488602539065096041152230846735030788028556655571717967583966686640 >>> (21*j.val))=true) i)
private theorem b253_448 (i : Fin 16) : fixed 253 (448+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (448+j.val) (124465025035255966943545870378228452864528854767115791268542463846080089920275399434423122863966941240 >>> (21*j.val))=true) i)
private theorem b253_464 (i : Fin 16) : fixed 253 (464+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (464+j.val) (54664139392919421406207618576580562278360582989903830577866467814938259576505972242285203519120084946 >>> (21*j.val))=true) i)
private theorem b253_480 (i : Fin 16) : fixed 253 (480+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (480+j.val) (89130442783728245115131485711530342739230784580291770917449941105867034142240004452666430618729478204 >>> (21*j.val))=true) i)
private theorem b253_496 (i : Fin 16) : fixed 253 (496+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 253 (496+j.val) (124673283865216587437742439395835123873136550500714542036983508409242678939489324375642345942940675576 >>> (21*j.val))=true) i)
theorem byMask253 (k : ℕ) (hk : k < 512) : fixed 253 k := by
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
            simpa only [Nat.zero_add] using b253_0 ⟨k,by omega⟩
          ·
            have he : 16+(k-16)=k := by omega
            simpa only [he] using b253_16 ⟨k-16,by omega⟩
        ·
          by_cases h48 : k < 48
          ·
            have he : 32+(k-32)=k := by omega
            simpa only [he] using b253_32 ⟨k-32,by omega⟩
          ·
            have he : 48+(k-48)=k := by omega
            simpa only [he] using b253_48 ⟨k-48,by omega⟩
      ·
        by_cases h96 : k < 96
        ·
          by_cases h80 : k < 80
          ·
            have he : 64+(k-64)=k := by omega
            simpa only [he] using b253_64 ⟨k-64,by omega⟩
          ·
            have he : 80+(k-80)=k := by omega
            simpa only [he] using b253_80 ⟨k-80,by omega⟩
        ·
          by_cases h112 : k < 112
          ·
            have he : 96+(k-96)=k := by omega
            simpa only [he] using b253_96 ⟨k-96,by omega⟩
          ·
            have he : 112+(k-112)=k := by omega
            simpa only [he] using b253_112 ⟨k-112,by omega⟩
    ·
      by_cases h192 : k < 192
      ·
        by_cases h160 : k < 160
        ·
          by_cases h144 : k < 144
          ·
            have he : 128+(k-128)=k := by omega
            simpa only [he] using b253_128 ⟨k-128,by omega⟩
          ·
            have he : 144+(k-144)=k := by omega
            simpa only [he] using b253_144 ⟨k-144,by omega⟩
        ·
          by_cases h176 : k < 176
          ·
            have he : 160+(k-160)=k := by omega
            simpa only [he] using b253_160 ⟨k-160,by omega⟩
          ·
            have he : 176+(k-176)=k := by omega
            simpa only [he] using b253_176 ⟨k-176,by omega⟩
      ·
        by_cases h224 : k < 224
        ·
          by_cases h208 : k < 208
          ·
            have he : 192+(k-192)=k := by omega
            simpa only [he] using b253_192 ⟨k-192,by omega⟩
          ·
            have he : 208+(k-208)=k := by omega
            simpa only [he] using b253_208 ⟨k-208,by omega⟩
        ·
          by_cases h240 : k < 240
          ·
            have he : 224+(k-224)=k := by omega
            simpa only [he] using b253_224 ⟨k-224,by omega⟩
          ·
            have he : 240+(k-240)=k := by omega
            simpa only [he] using b253_240 ⟨k-240,by omega⟩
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
            simpa only [he] using b253_256 ⟨k-256,by omega⟩
          ·
            have he : 272+(k-272)=k := by omega
            simpa only [he] using b253_272 ⟨k-272,by omega⟩
        ·
          by_cases h304 : k < 304
          ·
            have he : 288+(k-288)=k := by omega
            simpa only [he] using b253_288 ⟨k-288,by omega⟩
          ·
            have he : 304+(k-304)=k := by omega
            simpa only [he] using b253_304 ⟨k-304,by omega⟩
      ·
        by_cases h352 : k < 352
        ·
          by_cases h336 : k < 336
          ·
            have he : 320+(k-320)=k := by omega
            simpa only [he] using b253_320 ⟨k-320,by omega⟩
          ·
            have he : 336+(k-336)=k := by omega
            simpa only [he] using b253_336 ⟨k-336,by omega⟩
        ·
          by_cases h368 : k < 368
          ·
            have he : 352+(k-352)=k := by omega
            simpa only [he] using b253_352 ⟨k-352,by omega⟩
          ·
            have he : 368+(k-368)=k := by omega
            simpa only [he] using b253_368 ⟨k-368,by omega⟩
    ·
      by_cases h448 : k < 448
      ·
        by_cases h416 : k < 416
        ·
          by_cases h400 : k < 400
          ·
            have he : 384+(k-384)=k := by omega
            simpa only [he] using b253_384 ⟨k-384,by omega⟩
          ·
            have he : 400+(k-400)=k := by omega
            simpa only [he] using b253_400 ⟨k-400,by omega⟩
        ·
          by_cases h432 : k < 432
          ·
            have he : 416+(k-416)=k := by omega
            simpa only [he] using b253_416 ⟨k-416,by omega⟩
          ·
            have he : 432+(k-432)=k := by omega
            simpa only [he] using b253_432 ⟨k-432,by omega⟩
      ·
        by_cases h480 : k < 480
        ·
          by_cases h464 : k < 464
          ·
            have he : 448+(k-448)=k := by omega
            simpa only [he] using b253_448 ⟨k-448,by omega⟩
          ·
            have he : 464+(k-464)=k := by omega
            simpa only [he] using b253_464 ⟨k-464,by omega⟩
        ·
          by_cases h496 : k < 496
          ·
            have he : 480+(k-480)=k := by omega
            simpa only [he] using b253_480 ⟨k-480,by omega⟩
          ·
            have he : 496+(k-496)=k := by omega
            simpa only [he] using b253_496 ⟨k-496,by omega⟩
private theorem b254_0 (i : Fin 16) : fixed 254 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (0+j.val) (520647080630636559228676603258231876652539216054465691707230781455712076224344952408049572676370432 >>> (21*j.val))=true) i)
private theorem b254_16 (i : Fin 16) : fixed 254 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (16+j.val) (270937400892715657245961016527108646954504947129174592769597117307039807469539129653776254683316354 >>> (21*j.val))=true) i)
private theorem b254_32 (i : Fin 16) : fixed 254 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (32+j.val) (2088795948433176138166510404419404882166627336804823892596263018084405298703400731310239209236742148 >>> (21*j.val))=true) i)
private theorem b254_48 (i : Fin 16) : fixed 254 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (48+j.val) (2186717624065706724144597366137207366358484283754429438338977921347904651237478442091297600029330480 >>> (21*j.val))=true) i)
private theorem b254_64 (i : Fin 16) : fixed 254 (64+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (64+j.val) (15623620051939793856457055899032012028791960422991859444532945757934094212863935923436037467818426440 >>> (21*j.val))=true) i)
private theorem b254_80 (i : Fin 16) : fixed 254 (80+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (80+j.val) (7080740456449847157643544452494049659435900184437854737438168897514377209217604337874301919111942786 >>> (21*j.val))=true) i)
private theorem b254_96 (i : Fin 16) : fixed 254 (96+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (96+j.val) (11389026388688317950671970109898721656841826674306056781456135503420292156067285639580339867373027404 >>> (21*j.val))=true) i)
private theorem b254_112 (i : Fin 16) : fixed 254 (112+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (112+j.val) (15831876702238117263023145101207871671796902288675571317873712261055378871538224024353921398460128648 >>> (21*j.val))=true) i)
private theorem b254_128 (i : Fin 16) : fixed 254 (128+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (128+j.val) (6332076308502691228482909412507782132487416331780279893289028048128268580762901675809463061247426690 >>> (21*j.val))=true) i)
private theorem b254_144 (i : Fin 16) : fixed 254 (144+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (144+j.val) (8575591075103796914263849146098659148210204633770667787410847910016571934393612476188429979930920066 >>> (21*j.val))=true) i)
private theorem b254_160 (i : Fin 16) : fixed 254 (160+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (160+j.val) (6484473716401882531465148074258440420548899050395331924454325431476645328348833668808061035435082756 >>> (21*j.val))=true) i)
private theorem b254_176 (i : Fin 16) : fixed 254 (176+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (176+j.val) (6540328526400089324073958707391739541094429571554953994740659308738236198239646191696743734525824178 >>> (21*j.val))=true) i)
private theorem b254_192 (i : Fin 16) : fixed 254 (192+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (192+j.val) (7080740456449847157643544452494049659435900184437838537439993670810608510363820645316801095352188955 >>> (21*j.val))=true) i)
private theorem b254_208 (i : Fin 16) : fixed 254 (208+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (208+j.val) (7652933677034257872302043959015235397301324795541139044740075900060456656923095419344019089241780354 >>> (21*j.val))=true) i)
private theorem b254_224 (i : Fin 16) : fixed 254 (224+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (224+j.val) (8738126735177305539983174904490573244268350411262255360597948910274657471809366055394865927275266083 >>> (21*j.val))=true) i)
private theorem b254_240 (i : Fin 16) : fixed 254 (240+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (240+j.val) (8746804186635983640552228816401633286428550658131609086709289153278198645802824194387057308898189723 >>> (21*j.val))=true) i)
private theorem b254_256 (i : Fin 16) : fixed 254 (256+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (256+j.val) (9907719124102665530157394061101763726205545963188571086386984133411330061859900830838823715738763268 >>> (21*j.val))=true) i)
private theorem b254_272 (i : Fin 16) : fixed 254 (272+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (272+j.val) (7926874059238732696998951110476847529796647508709187408951843721490834614983323938630993072300835844 >>> (21*j.val))=true) i)
private theorem b254_288 (i : Fin 16) : fixed 254 (288+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (288+j.val) (13053289620821427499776757958114845203576173583401773291007669709215571722679040854585997700775428132 >>> (21*j.val))=true) i)
private theorem b254_304 (i : Fin 16) : fixed 254 (304+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (304+j.val) (10115972673907223395544358230070554573909355841382709526552998458460278869954402822493411080444857396 >>> (21*j.val))=true) i)
private theorem b254_320 (i : Fin 16) : fixed 254 (320+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (320+j.val) (11389026388688317950671970109898721656841826674306035883314200652007747219412909321033625318608341509 >>> (21*j.val))=true) i)
private theorem b254_336 (i : Fin 16) : fixed 254 (336+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (336+j.val) (8738126735177305539983174904490573244268350411262251505401214751057215874227576743011392546765081410 >>> (21*j.val))=true) i)
private theorem b254_352 (i : Fin 16) : fixed 254 (352+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (352+j.val) (13046451162497281220129156037473231202456580892197981445192944911676624342422489556630155145647407428 >>> (21*j.val))=true) i)
private theorem b254_368 (i : Fin 16) : fixed 254 (368+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (368+j.val) (13055092236815145824123621109082135540160993661595417520821215219239017651935937768743734464940632965 >>> (21*j.val))=true) i)
private theorem b254_384 (i : Fin 16) : fixed 254 (384+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (384+j.val) (15815859538297713403821999865835774579898030552416340933497858235351913595012897626073876032923896880 >>> (21*j.val))=true) i)
private theorem b254_400 (i : Fin 16) : fixed 254 (400+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (400+j.val) (8439243953605255542571041313829350290804018853729363281945586484875156408863841148671298423211691186 >>> (21*j.val))=true) i)
private theorem b254_416 (i : Fin 16) : fixed 254 (416+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (416+j.val) (13050322639284233394176154730100891500184379521992056052788453652662239883103977521938649045744503860 >>> (21*j.val))=true) i)
private theorem b254_432 (i : Fin 16) : fixed 254 (432+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (432+j.val) (17190365110208853715375770919580209677476049093843836540814939199526687370318465760079653605929414064 >>> (21*j.val))=true) i)
private theorem b254_448 (i : Fin 16) : fixed 254 (448+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (448+j.val) (15831876702238117263023145101207871671796902288675534890384175063353627821814733722713379536126349248 >>> (21*j.val))=true) i)
private theorem b254_464 (i : Fin 16) : fixed 254 (464+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (464+j.val) (8746804186635983640552228816401633286428550658131604011355147869664265385238056142545527633055084730 >>> (21*j.val))=true) i)
private theorem b254_480 (i : Fin 16) : fixed 254 (480+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (480+j.val) (13055092236815145824123621109082135540160993661595409677994180699310556931327720693669519958344748996 >>> (21*j.val))=true) i)
private theorem b254_496 (i : Fin 16) : fixed 254 (496+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 254 (496+j.val) (17497947245673131333368723849596428062006765051051259417912916014757497461688434303339541106763263480 >>> (21*j.val))=true) i)
theorem byMask254 (k : ℕ) (hk : k < 512) : fixed 254 k := by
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
            simpa only [Nat.zero_add] using b254_0 ⟨k,by omega⟩
          ·
            have he : 16+(k-16)=k := by omega
            simpa only [he] using b254_16 ⟨k-16,by omega⟩
        ·
          by_cases h48 : k < 48
          ·
            have he : 32+(k-32)=k := by omega
            simpa only [he] using b254_32 ⟨k-32,by omega⟩
          ·
            have he : 48+(k-48)=k := by omega
            simpa only [he] using b254_48 ⟨k-48,by omega⟩
      ·
        by_cases h96 : k < 96
        ·
          by_cases h80 : k < 80
          ·
            have he : 64+(k-64)=k := by omega
            simpa only [he] using b254_64 ⟨k-64,by omega⟩
          ·
            have he : 80+(k-80)=k := by omega
            simpa only [he] using b254_80 ⟨k-80,by omega⟩
        ·
          by_cases h112 : k < 112
          ·
            have he : 96+(k-96)=k := by omega
            simpa only [he] using b254_96 ⟨k-96,by omega⟩
          ·
            have he : 112+(k-112)=k := by omega
            simpa only [he] using b254_112 ⟨k-112,by omega⟩
    ·
      by_cases h192 : k < 192
      ·
        by_cases h160 : k < 160
        ·
          by_cases h144 : k < 144
          ·
            have he : 128+(k-128)=k := by omega
            simpa only [he] using b254_128 ⟨k-128,by omega⟩
          ·
            have he : 144+(k-144)=k := by omega
            simpa only [he] using b254_144 ⟨k-144,by omega⟩
        ·
          by_cases h176 : k < 176
          ·
            have he : 160+(k-160)=k := by omega
            simpa only [he] using b254_160 ⟨k-160,by omega⟩
          ·
            have he : 176+(k-176)=k := by omega
            simpa only [he] using b254_176 ⟨k-176,by omega⟩
      ·
        by_cases h224 : k < 224
        ·
          by_cases h208 : k < 208
          ·
            have he : 192+(k-192)=k := by omega
            simpa only [he] using b254_192 ⟨k-192,by omega⟩
          ·
            have he : 208+(k-208)=k := by omega
            simpa only [he] using b254_208 ⟨k-208,by omega⟩
        ·
          by_cases h240 : k < 240
          ·
            have he : 224+(k-224)=k := by omega
            simpa only [he] using b254_224 ⟨k-224,by omega⟩
          ·
            have he : 240+(k-240)=k := by omega
            simpa only [he] using b254_240 ⟨k-240,by omega⟩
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
            simpa only [he] using b254_256 ⟨k-256,by omega⟩
          ·
            have he : 272+(k-272)=k := by omega
            simpa only [he] using b254_272 ⟨k-272,by omega⟩
        ·
          by_cases h304 : k < 304
          ·
            have he : 288+(k-288)=k := by omega
            simpa only [he] using b254_288 ⟨k-288,by omega⟩
          ·
            have he : 304+(k-304)=k := by omega
            simpa only [he] using b254_304 ⟨k-304,by omega⟩
      ·
        by_cases h352 : k < 352
        ·
          by_cases h336 : k < 336
          ·
            have he : 320+(k-320)=k := by omega
            simpa only [he] using b254_320 ⟨k-320,by omega⟩
          ·
            have he : 336+(k-336)=k := by omega
            simpa only [he] using b254_336 ⟨k-336,by omega⟩
        ·
          by_cases h368 : k < 368
          ·
            have he : 352+(k-352)=k := by omega
            simpa only [he] using b254_352 ⟨k-352,by omega⟩
          ·
            have he : 368+(k-368)=k := by omega
            simpa only [he] using b254_368 ⟨k-368,by omega⟩
    ·
      by_cases h448 : k < 448
      ·
        by_cases h416 : k < 416
        ·
          by_cases h400 : k < 400
          ·
            have he : 384+(k-384)=k := by omega
            simpa only [he] using b254_384 ⟨k-384,by omega⟩
          ·
            have he : 400+(k-400)=k := by omega
            simpa only [he] using b254_400 ⟨k-400,by omega⟩
        ·
          by_cases h432 : k < 432
          ·
            have he : 416+(k-416)=k := by omega
            simpa only [he] using b254_416 ⟨k-416,by omega⟩
          ·
            have he : 432+(k-432)=k := by omega
            simpa only [he] using b254_432 ⟨k-432,by omega⟩
      ·
        by_cases h480 : k < 480
        ·
          by_cases h464 : k < 464
          ·
            have he : 448+(k-448)=k := by omega
            simpa only [he] using b254_448 ⟨k-448,by omega⟩
          ·
            have he : 464+(k-464)=k := by omega
            simpa only [he] using b254_464 ⟨k-464,by omega⟩
        ·
          by_cases h496 : k < 496
          ·
            have he : 480+(k-480)=k := by omega
            simpa only [he] using b254_480 ⟨k-480,by omega⟩
          ·
            have he : 496+(k-496)=k := by omega
            simpa only [he] using b254_496 ⟨k-496,by omega⟩
private theorem b255_0 (i : Fin 16) : fixed 255 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (0+j.val) (5616662069133752753974655968526206202077436607509708897943849104740725378173201435364733458193117247054835376717824 >>> (24*j.val))=true) i)
private theorem b255_16 (i : Fin 16) : fixed 255 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (16+j.val) (2153595670438613318030720890371354400349439314887301571578277919519810913898122380296845864899172531538158554251264 >>> (24*j.val))=true) i)
private theorem b255_32 (i : Fin 16) : fixed 255 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (32+j.val) (3624045640980981835359050437169690405923226122811038348572777012244295506036499599121930657660600374863072581388288 >>> (24*j.val))=true) i)
private theorem b255_48 (i : Fin 16) : fixed 255 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (48+j.val) (615506076699767153719450029463323270864246321809702123948036086156582376834562689860017923694451739978312097926144 >>> (24*j.val))=true) i)
private theorem b255_64 (i : Fin 16) : fixed 255 (64+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (64+j.val) (6097793877325430808983591462845610094862444647592672572953608232586292048174960647200117791742173032008201340715008 >>> (24*j.val))=true) i)
private theorem b255_80 (i : Fin 16) : fixed 255 (80+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (80+j.val) (7348346428110486126443928342761572493547354285556209508220125459913864192130880965822739423474488277119719721996288 >>> (24*j.val))=true) i)
private theorem b255_96 (i : Fin 16) : fixed 255 (96+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (96+j.val) (25393270624982483175063773623691820961290861785003340142987045927167561794058599384019921661277375917965568003577856 >>> (24*j.val))=true) i)
private theorem b255_112 (i : Fin 16) : fixed 255 (112+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (112+j.val) (6156413528331618835332393415357320361496865574087670312887292214520869930598969650876768363890540524533965897796608 >>> (24*j.val))=true) i)
private theorem b255_128 (i : Fin 16) : fixed 255 (128+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (128+j.val) (11032664323576759879899304377241753008036409974749681081168324033638904382787824650342791978265217654195795945127936 >>> (24*j.val))=true) i)
private theorem b255_144 (i : Fin 16) : fixed 255 (144+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (144+j.val) (10080677613072120108388922121596142542516026336854710584828192981199620988597508534559800423042880423387312756957184 >>> (24*j.val))=true) i)
private theorem b255_160 (i : Fin 16) : fixed 255 (160+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (160+j.val) (27887159940199985676629845949008275421110202642723820756185559749984936151991340641935546174600568512673165401925632 >>> (24*j.val))=true) i)
private theorem b255_176 (i : Fin 16) : fixed 255 (176+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (176+j.val) (4877040183023827259922803886671476665743400521567927344736199163749656398030789229112416321575082128807528281877504 >>> (24*j.val))=true) i)
private theorem b255_192 (i : Fin 16) : fixed 255 (192+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (192+j.val) (7348346428110486126443928342761572493547354285556209508218710942668893782239456045508724416196381139882835727712256 >>> (24*j.val))=true) i)
private theorem b255_208 (i : Fin 16) : fixed 255 (208+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (208+j.val) (2154102955666729021829584544002879717309488891955355969005550524831615660629017997342763746844870118657968950812672 >>> (24*j.val))=true) i)
private theorem b255_224 (i : Fin 16) : fixed 255 (224+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (224+j.val) (27973736619131703716526057268677038739547448473461631346458364584811303786526611726100979594076392203026377080670208 >>> (24*j.val))=true) i)
private theorem b255_240 (i : Fin 16) : fixed 255 (240+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (240+j.val) (4617328934570370208270131268923153721861922205060233898913570762814963898433698534724192118961167256096333348682752 >>> (24*j.val))=true) i)
private theorem b255_256 (i : Fin 16) : fixed 255 (256+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (256+j.val) (7538033049183824923437138878430664407190233305399330867413974464559765276931794744744038096159892006532845689374720 >>> (24*j.val))=true) i)
private theorem b255_272 (i : Fin 16) : fixed 255 (272+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (272+j.val) (22432829167499929369923885973649518548252956938183757507005655914274541642525860757927709039391434637659490646239232 >>> (24*j.val))=true) i)
private theorem b255_288 (i : Fin 16) : fixed 255 (288+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (288+j.val) (2844949509053905779787390478711045850768556900741354362258376366864051452611315793891299762484816353597371492337920 >>> (24*j.val))=true) i)
private theorem b255_304 (i : Fin 16) : fixed 255 (304+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (304+j.val) (4924726498885239642696769886931650454182284614386915914656400095582756967135579006536286841056753368148715289733504 >>> (24*j.val))=true) i)
private theorem b255_320 (i : Fin 16) : fixed 255 (320+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (320+j.val) (25393270624982483175063773623691820961290861785003340142986422392999533571967069554440900478857938235658379392715264 >>> (24*j.val))=true) i)
private theorem b255_336 (i : Fin 16) : fixed 255 (336+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (336+j.val) (27973736619131703716526057268677038739547448473461631346459233509834766714312808787604015339894315440169556003588608 >>> (24*j.val))=true) i)
private theorem b255_352 (i : Fin 16) : fixed 255 (352+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (352+j.val) (3672239046155646971367873424033169441421974753888424500303665198528091018937566672459975559968831264286586027903232 >>> (24*j.val))=true) i)
private theorem b255_368 (i : Fin 16) : fixed 255 (368+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (368+j.val) (4922789790183323650860067308230251009288063301800823979572699152225563944726254533498361487643096904061803551812480 >>> (24*j.val))=true) i)
private theorem b255_384 (i : Fin 16) : fixed 255 (384+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (384+j.val) (6155060762643570382858488182903841423526188159843870437737398498192111799727309410890907331557014715285587894668288 >>> (24*j.val))=true) i)
private theorem b255_400 (i : Fin 16) : fixed 255 (400+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (400+j.val) (4615977690045277644962164985737380340659377749382963868999506383142528268034978334425427080366939156511801364655104 >>> (24*j.val))=true) i)
private theorem b255_416 (i : Fin 16) : fixed 255 (416+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (416+j.val) (4836214621000871309619364452331409696318870232854067051007896967476448665845132866695246357040253817349671393192320 >>> (24*j.val))=true) i)
private theorem b255_432 (i : Fin 16) : fixed 255 (432+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (432+j.val) (4923879514006687442277650783656450097218000685689384108524007850941087983855231857938624060226067733673161485675904 >>> (24*j.val))=true) i)
private theorem b255_448 (i : Fin 16) : fixed 255 (448+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (448+j.val) (6156413528331618835332393415357320361496865574087670312886409712544724636103290016641659170537667377196227769695744 >>> (24*j.val))=true) i)
private theorem b255_464 (i : Fin 16) : fixed 255 (464+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (464+j.val) (4617328934570370208270131268923153721861922205060233898913612352469550318434673315065568968968228318029304152817152 >>> (24*j.val))=true) i)
private theorem b255_480 (i : Fin 16) : fixed 255 (480+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (480+j.val) (4922789790183323650860067308230251009288063301800823979572713252981233617784708539010500722395917910365438279387584 >>> (24*j.val))=true) i)
private theorem b255_496 (i : Fin 16) : fixed 255 (496+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 255 (496+j.val) (4925232279694737363771364716044831882387142419004034822690481558471024128547860579182253995146367203695962339147136 >>> (24*j.val))=true) i)
theorem byMask255 (k : ℕ) (hk : k < 512) : fixed 255 k := by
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
            simpa only [Nat.zero_add] using b255_0 ⟨k,by omega⟩
          ·
            have he : 16+(k-16)=k := by omega
            simpa only [he] using b255_16 ⟨k-16,by omega⟩
        ·
          by_cases h48 : k < 48
          ·
            have he : 32+(k-32)=k := by omega
            simpa only [he] using b255_32 ⟨k-32,by omega⟩
          ·
            have he : 48+(k-48)=k := by omega
            simpa only [he] using b255_48 ⟨k-48,by omega⟩
      ·
        by_cases h96 : k < 96
        ·
          by_cases h80 : k < 80
          ·
            have he : 64+(k-64)=k := by omega
            simpa only [he] using b255_64 ⟨k-64,by omega⟩
          ·
            have he : 80+(k-80)=k := by omega
            simpa only [he] using b255_80 ⟨k-80,by omega⟩
        ·
          by_cases h112 : k < 112
          ·
            have he : 96+(k-96)=k := by omega
            simpa only [he] using b255_96 ⟨k-96,by omega⟩
          ·
            have he : 112+(k-112)=k := by omega
            simpa only [he] using b255_112 ⟨k-112,by omega⟩
    ·
      by_cases h192 : k < 192
      ·
        by_cases h160 : k < 160
        ·
          by_cases h144 : k < 144
          ·
            have he : 128+(k-128)=k := by omega
            simpa only [he] using b255_128 ⟨k-128,by omega⟩
          ·
            have he : 144+(k-144)=k := by omega
            simpa only [he] using b255_144 ⟨k-144,by omega⟩
        ·
          by_cases h176 : k < 176
          ·
            have he : 160+(k-160)=k := by omega
            simpa only [he] using b255_160 ⟨k-160,by omega⟩
          ·
            have he : 176+(k-176)=k := by omega
            simpa only [he] using b255_176 ⟨k-176,by omega⟩
      ·
        by_cases h224 : k < 224
        ·
          by_cases h208 : k < 208
          ·
            have he : 192+(k-192)=k := by omega
            simpa only [he] using b255_192 ⟨k-192,by omega⟩
          ·
            have he : 208+(k-208)=k := by omega
            simpa only [he] using b255_208 ⟨k-208,by omega⟩
        ·
          by_cases h240 : k < 240
          ·
            have he : 224+(k-224)=k := by omega
            simpa only [he] using b255_224 ⟨k-224,by omega⟩
          ·
            have he : 240+(k-240)=k := by omega
            simpa only [he] using b255_240 ⟨k-240,by omega⟩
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
            simpa only [he] using b255_256 ⟨k-256,by omega⟩
          ·
            have he : 272+(k-272)=k := by omega
            simpa only [he] using b255_272 ⟨k-272,by omega⟩
        ·
          by_cases h304 : k < 304
          ·
            have he : 288+(k-288)=k := by omega
            simpa only [he] using b255_288 ⟨k-288,by omega⟩
          ·
            have he : 304+(k-304)=k := by omega
            simpa only [he] using b255_304 ⟨k-304,by omega⟩
      ·
        by_cases h352 : k < 352
        ·
          by_cases h336 : k < 336
          ·
            have he : 320+(k-320)=k := by omega
            simpa only [he] using b255_320 ⟨k-320,by omega⟩
          ·
            have he : 336+(k-336)=k := by omega
            simpa only [he] using b255_336 ⟨k-336,by omega⟩
        ·
          by_cases h368 : k < 368
          ·
            have he : 352+(k-352)=k := by omega
            simpa only [he] using b255_352 ⟨k-352,by omega⟩
          ·
            have he : 368+(k-368)=k := by omega
            simpa only [he] using b255_368 ⟨k-368,by omega⟩
    ·
      by_cases h448 : k < 448
      ·
        by_cases h416 : k < 416
        ·
          by_cases h400 : k < 400
          ·
            have he : 384+(k-384)=k := by omega
            simpa only [he] using b255_384 ⟨k-384,by omega⟩
          ·
            have he : 400+(k-400)=k := by omega
            simpa only [he] using b255_400 ⟨k-400,by omega⟩
        ·
          by_cases h432 : k < 432
          ·
            have he : 416+(k-416)=k := by omega
            simpa only [he] using b255_416 ⟨k-416,by omega⟩
          ·
            have he : 432+(k-432)=k := by omega
            simpa only [he] using b255_432 ⟨k-432,by omega⟩
      ·
        by_cases h480 : k < 480
        ·
          by_cases h464 : k < 464
          ·
            have he : 448+(k-448)=k := by omega
            simpa only [he] using b255_448 ⟨k-448,by omega⟩
          ·
            have he : 464+(k-464)=k := by omega
            simpa only [he] using b255_464 ⟨k-464,by omega⟩
        ·
          by_cases h496 : k < 496
          ·
            have he : 480+(k-480)=k := by omega
            simpa only [he] using b255_480 ⟨k-480,by omega⟩
          ·
            have he : 496+(k-496)=k := by omega
            simpa only [he] using b255_496 ⟨k-496,by omega⟩
end Sun34.Cube
