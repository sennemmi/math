import CubeCore
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Sun34.Cube
private theorem b112_0 (i : Fin 8) : fixed 112 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 112 (0+j.val) (4656374412925089616384 >>> (9*j.val))=true) i)
theorem byMask112 (k : ℕ) (hk : k < 8) : fixed 112 k := by
  simpa only [Nat.zero_add] using b112_0 ⟨k,by omega⟩
private theorem b113_0 (i : Fin 8) : fixed 113 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 113 (0+j.val) (69474577711160532722891362304 >>> (12*j.val))=true) i)
theorem byMask113 (k : ℕ) (hk : k < 8) : fixed 113 k := by
  simpa only [Nat.zero_add] using b113_0 ⟨k,by omega⟩
private theorem b114_0 (i : Fin 8) : fixed 114 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 114 (0+j.val) (69474577388279344161628360704 >>> (12*j.val))=true) i)
theorem byMask114 (k : ℕ) (hk : k < 8) : fixed 114 k := by
  simpa only [Nat.zero_add] using b114_0 ⟨k,by omega⟩
private theorem b115_0 (i : Fin 16) : fixed 115 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 115 (0+j.val) (417190032875050745750388298063083061831069127518854646711121941346156544 >>> (15*j.val))=true) i)
private theorem b115_16 (i : Fin 16) : fixed 115 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 115 (16+j.val) (1630526706978726766873587955718553479520367843317004216257705827577167890 >>> (15*j.val))=true) i)
private theorem b115_32 (i : Fin 16) : fixed 115 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 115 (32+j.val) (1687353223539424499592472344760845404966352898591904944032111379349899296 >>> (15*j.val))=true) i)
private theorem b115_48 (i : Fin 16) : fixed 115 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 115 (48+j.val) (1742690200494993204977841675030059906092962174961154031401707469978165254 >>> (15*j.val))=true) i)
theorem byMask115 (k : ℕ) (hk : k < 64) : fixed 115 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b115_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b115_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b115_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b115_48 ⟨k-48,by omega⟩
private theorem b116_0 (i : Fin 8) : fixed 116 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 116 (0+j.val) (8801235349365131000827641856 >>> (12*j.val))=true) i)
theorem byMask116 (k : ℕ) (hk : k < 8) : fixed 116 k := by
  simpa only [Nat.zero_add] using b116_0 ⟨k,by omega⟩
private theorem b117_0 (i : Fin 16) : fixed 117 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 117 (0+j.val) (417219612666064059681809828051842791469546663153487355133625126883721216 >>> (15*j.val))=true) i)
private theorem b117_16 (i : Fin 16) : fixed 117 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 117 (16+j.val) (1632018736971485688885378709734754532185354963184174393869774773211955218 >>> (15*j.val))=true) i)
private theorem b117_32 (i : Fin 16) : fixed 117 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 117 (32+j.val) (1245756865819352596331415312409816550428768810877572677776460059474149408 >>> (15*j.val))=true) i)
private theorem b117_48 (i : Fin 16) : fixed 117 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 117 (48+j.val) (1742683473261087170186315527336569112352237901774597168353776559760564230 >>> (15*j.val))=true) i)
theorem byMask117 (k : ℕ) (hk : k < 64) : fixed 117 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b117_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b117_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b117_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b117_48 ⟨k-48,by omega⟩
private theorem b118_0 (i : Fin 16) : fixed 118 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 118 (0+j.val) (414954977870484773708766123051735443513510969352549710366345449450012672 >>> (15*j.val))=true) i)
private theorem b118_16 (i : Fin 16) : fixed 118 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 118 (16+j.val) (1632036429437194523623656945493401345039280144148650447298867723319705618 >>> (15*j.val))=true) i)
private theorem b118_32 (i : Fin 16) : fixed 118 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 118 (32+j.val) (1686594660002446686155680986599782758064594328972809009162654837830467616 >>> (15*j.val))=true) i)
private theorem b118_48 (i : Fin 16) : fixed 118 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 118 (48+j.val) (1742683473671659840494487492782041824232242144241073378332493430697189382 >>> (15*j.val))=true) i)
theorem byMask118 (k : ℕ) (hk : k < 64) : fixed 118 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b118_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b118_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b118_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b118_48 ⟨k-48,by omega⟩
private theorem b119_0 (i : Fin 16) : fixed 119 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 119 (0+j.val) (77585760371129068626391411939272105725910864104062067751125266905115119240342749052928 >>> (18*j.val))=true) i)
private theorem b119_16 (i : Fin 16) : fixed 119 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 119 (16+j.val) (459366132878666313353292290238512047646017566329255176101756164638291829994771682755584 >>> (18*j.val))=true) i)
private theorem b119_32 (i : Fin 16) : fixed 119 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 119 (32+j.val) (60177407055492025582902404436903886826866851620507575263236551294173855163831657038080 >>> (18*j.val))=true) i)
private theorem b119_48 (i : Fin 16) : fixed 119 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 119 (48+j.val) (490510403598906691437214302692741129813754083416364842579963657224930959638153691925888 >>> (18*j.val))=true) i)
theorem byMask119 (k : ℕ) (hk : k < 64) : fixed 119 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b119_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b119_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b119_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b119_48 ⟨k-48,by omega⟩
private theorem b120_0 (i : Fin 8) : fixed 120 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 8, check 120 (0+j.val) (1220439364161741984972673024 >>> (12*j.val))=true) i)
theorem byMask120 (k : ℕ) (hk : k < 8) : fixed 120 k := by
  simpa only [Nat.zero_add] using b120_0 ⟨k,by omega⟩
private theorem b121_0 (i : Fin 16) : fixed 121 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 121 (0+j.val) (248126827894153867808627108778978758224704354256807397062552862945476608 >>> (15*j.val))=true) i)
private theorem b121_16 (i : Fin 16) : fixed 121 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 121 (16+j.val) (1559568127350784212532540898817221770269766938386418881838375725015793682 >>> (15*j.val))=true) i)
private theorem b121_32 (i : Fin 16) : fixed 121 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 121 (32+j.val) (1124968737075061452603929008139092663980090805672790725760468834926870560 >>> (15*j.val))=true) i)
private theorem b121_48 (i : Fin 16) : fixed 121 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 121 (48+j.val) (1573585527349938188699019718397801762579882552689526601722361964841361414 >>> (15*j.val))=true) i)
theorem byMask121 (k : ℕ) (hk : k < 64) : fixed 121 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b121_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b121_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b121_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b121_48 ⟨k-48,by omega⟩
private theorem b122_0 (i : Fin 16) : fixed 122 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 122 (0+j.val) (245862191537168929430046667629668542226917410329935354843626874681425920 >>> (15*j.val))=true) i)
private theorem b122_16 (i : Fin 16) : fixed 122 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 122 (16+j.val) (1558058370269934438519168888144945745633858052369502866771831449018728466 >>> (15*j.val))=true) i)
private theorem b122_32 (i : Fin 16) : fixed 122 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 122 (32+j.val) (1124971777854991443462486716290941423513481020777997988791412073855729696 >>> (15*j.val))=true) i)
private theorem b122_48 (i : Fin 16) : fixed 122 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 122 (48+j.val) (1573585527349956983223023392189882822328546057361469571027558684648759302 >>> (15*j.val))=true) i)
theorem byMask122 (k : ℕ) (hk : k < 64) : fixed 122 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b122_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b122_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b122_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b122_48 ⟨k-48,by omega⟩
private theorem b123_0 (i : Fin 16) : fixed 123 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 123 (0+j.val) (118381677420729433321561237583062793035574026160013473606380135395712454897115370356736 >>> (18*j.val))=true) i)
private theorem b123_16 (i : Fin 16) : fixed 123 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 123 (16+j.val) (217457691053480500453590314730385816763476077517259568523143367458280149859470650967040 >>> (18*j.val))=true) i)
private theorem b123_32 (i : Fin 16) : fixed 123 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 123 (32+j.val) (442640341970253937775313676033333623162968601135963451222240149134371121640347806073088 >>> (18*j.val))=true) i)
private theorem b123_48 (i : Fin 16) : fixed 123 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 123 (48+j.val) (442915171369509807354124379707080561119272372857590977892622145096169033359047897670016 >>> (18*j.val))=true) i)
theorem byMask123 (k : ℕ) (hk : k < 64) : fixed 123 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b123_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b123_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b123_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b123_48 ⟨k-48,by omega⟩
private theorem b124_0 (i : Fin 16) : fixed 124 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 124 (0+j.val) (199778388275366828124263432003057610377392195551532804910853786563805184 >>> (15*j.val))=true) i)
private theorem b124_16 (i : Fin 16) : fixed 124 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 124 (16+j.val) (205278454972988611688181910675365906510106645477501749485202397689578512 >>> (15*j.val))=true) i)
private theorem b124_32 (i : Fin 16) : fixed 124 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 124 (32+j.val) (165485085379412383830773025356792670465606136645120286769376747186063392 >>> (15*j.val))=true) i)
private theorem b124_48 (i : Fin 16) : fixed 124 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 124 (48+j.val) (220807753888620240103843187404077230468162246767431773299125344375606320 >>> (15*j.val))=true) i)
theorem byMask124 (k : ℕ) (hk : k < 64) : fixed 124 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b124_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b124_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b124_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b124_48 ⟨k-48,by omega⟩
private theorem b125_0 (i : Fin 16) : fixed 125 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 125 (0+j.val) (56231212882361926964405262524282489996914770263597889715920291958928164711789102104576 >>> (18*j.val))=true) i)
private theorem b125_16 (i : Fin 16) : fixed 125 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 125 (16+j.val) (58204373193132260182808139981542871575501713143129130892049593829783788319935855337600 >>> (18*j.val))=true) i)
private theorem b125_32 (i : Fin 16) : fixed 125 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 125 (32+j.val) (365936286083197934804435258714187697691430221559419444697276209671518955926812350234880 >>> (18*j.val))=true) i)
private theorem b125_48 (i : Fin 16) : fixed 125 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 125 (48+j.val) (62150464019066186931148026768517899829043305132057570155139337288641779599941696512384 >>> (18*j.val))=true) i)
theorem byMask125 (k : ℕ) (hk : k < 64) : fixed 125 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b125_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b125_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b125_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b125_48 ⟨k-48,by omega⟩
private theorem b126_0 (i : Fin 16) : fixed 126 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 126 (0+j.val) (69816978238031339717368671578287392669668878911251881190737443003938626171227986984960 >>> (18*j.val))=true) i)
private theorem b126_16 (i : Fin 16) : fixed 126 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 126 (16+j.val) (217459024803415857360727025782978955319719536706153707249352963051174845282341016051728 >>> (18*j.val))=true) i)
private theorem b126_32 (i : Fin 16) : fixed 126 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 126 (32+j.val) (365936286083692653869751362982008756851844635433331442038686146056430554898230526871808 >>> (18*j.val))=true) i)
private theorem b126_48 (i : Fin 16) : fixed 126 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 126 (48+j.val) (62150464019066188063499509643071643569849769034062013354934193321097056919696749912448 >>> (18*j.val))=true) i)
theorem byMask126 (k : ℕ) (hk : k < 64) : fixed 126 k := by
  by_cases h32 : k < 32
  ·
    by_cases h16 : k < 16
    ·
      simpa only [Nat.zero_add] using b126_0 ⟨k,by omega⟩
    ·
      have he : 16+(k-16)=k := by omega
      simpa only [he] using b126_16 ⟨k-16,by omega⟩
  ·
    by_cases h48 : k < 48
    ·
      have he : 32+(k-32)=k := by omega
      simpa only [he] using b126_32 ⟨k-32,by omega⟩
    ·
      have he : 48+(k-48)=k := by omega
      simpa only [he] using b126_48 ⟨k-48,by omega⟩
private theorem b127_0 (i : Fin 16) : fixed 127 (0+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (0+j.val) (15827665861193432625968850419025250987953898093918593042046136342671775155210574356409829798470221824 >>> (21*j.val))=true) i)
private theorem b127_16 (i : Fin 16) : fixed 127 (16+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (16+j.val) (61208873455798902007226974823511447343393244807089017989850183680649094991310350374692012976817840128 >>> (21*j.val))=true) i)
private theorem b127_32 (i : Fin 16) : fixed 127 (32+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (32+j.val) (103001609440620634372036732426407221849021550095641940919638910949772194467335230188071016699182186752 >>> (21*j.val))=true) i)
private theorem b127_48 (i : Fin 16) : fixed 127 (48+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (48+j.val) (17493742147544672730179446593223512317691323117488787786605189347267535949850115093574788413854518272 >>> (21*j.val))=true) i)
private theorem b127_64 (i : Fin 16) : fixed 127 (64+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (64+j.val) (124988885322494941390094239702684168306498330238342010418040995794966918552457535669372940786780377088 >>> (21*j.val))=true) i)
private theorem b127_80 (i : Fin 16) : fixed 127 (80+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (80+j.val) (129566332569903824818814405591455961466029590193405821099121740099186523498179306665928534454599950912 >>> (21*j.val))=true) i)
private theorem b127_96 (i : Fin 16) : fixed 127 (96+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (96+j.val) (138248065517399248023917701273695688032644986784849110311663073440442676630588147626053505114455445760 >>> (21*j.val))=true) i)
private theorem b127_112 (i : Fin 16) : fixed 127 (112+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (112+j.val) (138317502834043824620643607473108632715235541519123864780282113516762080092526155029283811548876303424 >>> (21*j.val))=true) i)
private theorem b127_128 (i : Fin 16) : fixed 127 (128+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (128+j.val) (125285274902411592951154094847095572001608113608270890000973096820240039857375535113997789106497134592 >>> (21*j.val))=true) i)
private theorem b127_144 (i : Fin 16) : fixed 127 (144+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (144+j.val) (43571488859572694650983129720399553816722101451582405509000631709582656818122006100503820999831594000 >>> (21*j.val))=true) i)
private theorem b127_160 (i : Fin 16) : fixed 127 (160+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (160+j.val) (51875696452026527729360986927045055263973451484432944770389935297717521810801005530529552543998018832 >>> (21*j.val))=true) i)
private theorem b127_176 (i : Fin 16) : fixed 127 (176+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (176+j.val) (138613876780463553839765486406847197223192166169927926057072355967103197599164546311347022538920897536 >>> (21*j.val))=true) i)
private theorem b127_192 (i : Fin 16) : fixed 127 (192+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (192+j.val) (129566332569903824818814405591455961466029590193405649837977203892271896702321455235151442771111149568 >>> (21*j.val))=true) i)
private theorem b127_208 (i : Fin 16) : fixed 127 (208+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (208+j.val) (61223291417270247133643418591136427950460135034882819653591923925676755204895910655499145613207412952 >>> (21*j.val))=true) i)
private theorem b127_224 (i : Fin 16) : fixed 127 (224+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (224+j.val) (95689594835476041888562050097133091417376278638562241345731379422993417732060071627226670502773653784 >>> (21*j.val))=true) i)
private theorem b127_240 (i : Fin 16) : fixed 127 (240+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (240+j.val) (131232436061346293339324628725154589615609015951524765068013761990606598813478240153603702800176243072 >>> (21*j.val))=true) i)
private theorem b127_256 (i : Fin 16) : fixed 127 (256+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (256+j.val) (126640575111517128634103030995712248552116709688580598773141574587280973335461653239076385324260131072 >>> (21*j.val))=true) i)
private theorem b127_272 (i : Fin 16) : fixed 127 (272+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (272+j.val) (63414822247974459281507408626173183511078779872533608154573610364522249810394039054795511627680580880 >>> (21*j.val))=true) i)
private theorem b127_288 (i : Fin 16) : fixed 127 (288+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (288+j.val) (80858363633190247424969603541649959452605788467714514500427523776644131632722985746960823256291082528 >>> (21*j.val))=true) i)
private theorem b127_304 (i : Fin 16) : fixed 127 (304+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (304+j.val) (139969160046012226094787015786318663381915296378976045604613869750850459189380742867731842805441694976 >>> (21*j.val))=true) i)
private theorem b127_320 (i : Fin 16) : fixed 127 (320+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (320+j.val) (138248065517399248023917701273695688032644986784849047130269845187409036140031241134640256696200727040 >>> (21*j.val))=true) i)
private theorem b127_336 (i : Fin 16) : fixed 127 (336+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (336+j.val) (95689594835476041888562050097133091417376278638562210504363166698843809005227696226352016394375682576 >>> (21*j.val))=true) i)
private theorem b127_352 (i : Fin 16) : fixed 127 (352+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (352+j.val) (104371316342378647509475097726877463383113139064564557169736083997478783286269756473589972970534621480 >>> (21*j.val))=true) i)
private theorem b127_368 (i : Fin 16) : fixed 127 (368+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (368+j.val) (139914158353615770689644279199051522128369931865230421552843726439974304251169401287403417363077688192 >>> (21*j.val))=true) i)
private theorem b127_384 (i : Fin 16) : fixed 127 (384+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (384+j.val) (126526801213355095280346790001111189780368196987075886676109214821705928410133170997559870266789792768 >>> (21*j.val))=true) i)
private theorem b127_400 (i : Fin 16) : fixed 127 (400+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (400+j.val) (131193979819961644236202767253772973131747022571068390971363553237133412222390507235280713313577282560 >>> (21*j.val))=true) i)
private theorem b127_416 (i : Fin 16) : fixed 127 (416+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (416+j.val) (137453492941383549199593871680127538163987960363465327584529756310217812327237036636955155178791832832 >>> (21*j.val))=true) i)
private theorem b127_432 (i : Fin 16) : fixed 127 (432+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (432+j.val) (139945130180412656734356748683194775377918721858299595491026254077942391637665952316639735030539840896 >>> (21*j.val))=true) i)
private theorem b127_448 (i : Fin 16) : fixed 127 (448+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (448+j.val) (138317502834043824620643607473108632715235541519123573360569609020723806565376755602468294614793092608 >>> (21*j.val))=true) i)
private theorem b127_464 (i : Fin 16) : fixed 127 (464+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (464+j.val) (131232436061346293339324628725154589615609015951524784899652510540456669395680409722503513510893035968 >>> (21*j.val))=true) i)
private theorem b127_480 (i : Fin 16) : fixed 127 (480+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (480+j.val) (139914158353615770689644279199051522128369931865230428276629986031313117901507026150853207889416322816 >>> (21*j.val))=true) i)
private theorem b127_496 (i : Fin 16) : fixed 127 (496+i.val) :=
  of_check _ _ _ ((by decide +kernel : ∀ j : Fin 16, check 127 (496+j.val) (139983579120392514973411590750093449054893369822581681588405627587091818897460931825849657960327019904 >>> (21*j.val))=true) i)
theorem byMask127 (k : ℕ) (hk : k < 512) : fixed 127 k := by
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
            simpa only [Nat.zero_add] using b127_0 ⟨k,by omega⟩
          ·
            have he : 16+(k-16)=k := by omega
            simpa only [he] using b127_16 ⟨k-16,by omega⟩
        ·
          by_cases h48 : k < 48
          ·
            have he : 32+(k-32)=k := by omega
            simpa only [he] using b127_32 ⟨k-32,by omega⟩
          ·
            have he : 48+(k-48)=k := by omega
            simpa only [he] using b127_48 ⟨k-48,by omega⟩
      ·
        by_cases h96 : k < 96
        ·
          by_cases h80 : k < 80
          ·
            have he : 64+(k-64)=k := by omega
            simpa only [he] using b127_64 ⟨k-64,by omega⟩
          ·
            have he : 80+(k-80)=k := by omega
            simpa only [he] using b127_80 ⟨k-80,by omega⟩
        ·
          by_cases h112 : k < 112
          ·
            have he : 96+(k-96)=k := by omega
            simpa only [he] using b127_96 ⟨k-96,by omega⟩
          ·
            have he : 112+(k-112)=k := by omega
            simpa only [he] using b127_112 ⟨k-112,by omega⟩
    ·
      by_cases h192 : k < 192
      ·
        by_cases h160 : k < 160
        ·
          by_cases h144 : k < 144
          ·
            have he : 128+(k-128)=k := by omega
            simpa only [he] using b127_128 ⟨k-128,by omega⟩
          ·
            have he : 144+(k-144)=k := by omega
            simpa only [he] using b127_144 ⟨k-144,by omega⟩
        ·
          by_cases h176 : k < 176
          ·
            have he : 160+(k-160)=k := by omega
            simpa only [he] using b127_160 ⟨k-160,by omega⟩
          ·
            have he : 176+(k-176)=k := by omega
            simpa only [he] using b127_176 ⟨k-176,by omega⟩
      ·
        by_cases h224 : k < 224
        ·
          by_cases h208 : k < 208
          ·
            have he : 192+(k-192)=k := by omega
            simpa only [he] using b127_192 ⟨k-192,by omega⟩
          ·
            have he : 208+(k-208)=k := by omega
            simpa only [he] using b127_208 ⟨k-208,by omega⟩
        ·
          by_cases h240 : k < 240
          ·
            have he : 224+(k-224)=k := by omega
            simpa only [he] using b127_224 ⟨k-224,by omega⟩
          ·
            have he : 240+(k-240)=k := by omega
            simpa only [he] using b127_240 ⟨k-240,by omega⟩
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
            simpa only [he] using b127_256 ⟨k-256,by omega⟩
          ·
            have he : 272+(k-272)=k := by omega
            simpa only [he] using b127_272 ⟨k-272,by omega⟩
        ·
          by_cases h304 : k < 304
          ·
            have he : 288+(k-288)=k := by omega
            simpa only [he] using b127_288 ⟨k-288,by omega⟩
          ·
            have he : 304+(k-304)=k := by omega
            simpa only [he] using b127_304 ⟨k-304,by omega⟩
      ·
        by_cases h352 : k < 352
        ·
          by_cases h336 : k < 336
          ·
            have he : 320+(k-320)=k := by omega
            simpa only [he] using b127_320 ⟨k-320,by omega⟩
          ·
            have he : 336+(k-336)=k := by omega
            simpa only [he] using b127_336 ⟨k-336,by omega⟩
        ·
          by_cases h368 : k < 368
          ·
            have he : 352+(k-352)=k := by omega
            simpa only [he] using b127_352 ⟨k-352,by omega⟩
          ·
            have he : 368+(k-368)=k := by omega
            simpa only [he] using b127_368 ⟨k-368,by omega⟩
    ·
      by_cases h448 : k < 448
      ·
        by_cases h416 : k < 416
        ·
          by_cases h400 : k < 400
          ·
            have he : 384+(k-384)=k := by omega
            simpa only [he] using b127_384 ⟨k-384,by omega⟩
          ·
            have he : 400+(k-400)=k := by omega
            simpa only [he] using b127_400 ⟨k-400,by omega⟩
        ·
          by_cases h432 : k < 432
          ·
            have he : 416+(k-416)=k := by omega
            simpa only [he] using b127_416 ⟨k-416,by omega⟩
          ·
            have he : 432+(k-432)=k := by omega
            simpa only [he] using b127_432 ⟨k-432,by omega⟩
      ·
        by_cases h480 : k < 480
        ·
          by_cases h464 : k < 464
          ·
            have he : 448+(k-448)=k := by omega
            simpa only [he] using b127_448 ⟨k-448,by omega⟩
          ·
            have he : 464+(k-464)=k := by omega
            simpa only [he] using b127_464 ⟨k-464,by omega⟩
        ·
          by_cases h496 : k < 496
          ·
            have he : 480+(k-480)=k := by omega
            simpa only [he] using b127_480 ⟨k-480,by omega⟩
          ·
            have he : 496+(k-496)=k := by omega
            simpa only [he] using b127_496 ⟨k-496,by omega⟩
end Sun34.Cube
