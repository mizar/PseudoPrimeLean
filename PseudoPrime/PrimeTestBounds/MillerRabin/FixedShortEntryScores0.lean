/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Removing uncovered bases on middle row 0 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem full :
    directScore midRow0 3 179871 = 57590332645495368963907936307655983482829019435 := by
  rw [covered_score, ShortRow.mesh_linear]
  decide +kernel

private theorem gain_170871 :
    directGain midRow0 170871 179871 = 287285312558853637102998312137854710871380811 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 170871) _]
  decide +kernel

private theorem entry_0_170871 :
    directScore midRow0 3 170871 = 56441191395259954415495943059104564639343496191 := by
  exact entry_back full (by decide) gain_170871 (by decide +kernel)

private theorem gain_161871 :
    directGain midRow0 161871 170871 = 302218907292242102822862757231345574748448267 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 161871) _]
  decide +kernel

private theorem entry_0_161871 :
    directScore midRow0 3 161871 = 55232315766090986004204492030179182340349703123 := by
  exact entry_back entry_0_170871 (by decide) gain_161871 (by decide +kernel)

private theorem gain_154449 :
    directGain midRow0 154449 161871 = 268306806637115771178438565659098990925065554 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 154449) _]
  decide +kernel

/-- The direct score at 154449 follows by removing the gains through 161871. -/
theorem entry_0_154449 :
    directScore midRow0 3 154449 = 54159088539542522919490737767542786376649440907 := by
  exact entry_back entry_0_161871 (by decide) gain_154449 (by decide +kernel)

private theorem gain_153812 :
    directGain midRow0 153812 154449 = 24967508825347427239317167581958077915386056 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 153812) _]
  decide +kernel

/-- The direct score at 153812 follows by removing the gains through 154449. -/
theorem entry_0_153812 :
    directScore midRow0 3 153812 = 54059218504241133210533469097214954064987896683 := by
  exact entry_back entry_0_154449 (by decide) gain_153812 (by decide +kernel)

private theorem gain_153090 :
    directGain midRow0 153090 153812 = 25109887254203448229412075139231263363030422 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 153090) _]
  decide +kernel

/-- The direct score at 153090 follows by removing the gains through 153812. -/
theorem entry_0_153090 :
    directScore midRow0 3 153090 = 53958778955224319417615820796658029011535774995 := by
  exact entry_back entry_0_153812 (by decide) gain_153090 (by decide +kernel)

private theorem gain_152401 :
    directGain midRow0 152401 153090 = 28473344023937417903127242566491707190890144 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 152401) _]
  decide +kernel

/-- The direct score at 152401 follows by removing the gains through 153090. -/
theorem entry_0_152401 :
    directScore midRow0 3 152401 = 53844885579128569746003311826392062182772214419 := by
  exact entry_back entry_0_153090 (by decide) gain_152401 (by decide +kernel)

private theorem gain_151686 :
    directGain midRow0 151686 152401 = 27258592770808871843332566502391252298948392 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 151686) _]
  decide +kernel

/-- The direct score at 151686 follows by removing the gains through 152401. -/
theorem entry_0_151686 :
    directScore midRow0 3 151686 = 53735851208045334258629981560382497173576420851 := by
  exact entry_back entry_0_152401 (by decide) gain_151686 (by decide +kernel)

private theorem gain_151016 :
    directGain midRow0 151016 151686 = 28335709772338541158515723387043455339960030 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 151016) _]
  decide +kernel

/-- The direct score at 151016 follows by removing the gains through 151686. -/
theorem entry_0_151016 :
    directScore midRow0 3 151016 = 53622508368955980093995918666834323352216580731 := by
  exact entry_back entry_0_151686 (by decide) gain_151016 (by decide +kernel)

private theorem gain_150367 :
    directGain midRow0 150367 151016 = 26629807897210274631577145305217985786180320 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 150367) _]
  decide +kernel

/-- The direct score at 150367 follows by removing the gains through 151016. -/
theorem entry_0_150367 :
    directScore midRow0 3 150367 = 53515989137367138995469610085613451409071859451 := by
  exact entry_back entry_0_151016 (by decide) gain_150367 (by decide +kernel)

private theorem gain_149728 :
    directGain midRow0 149728 150367 = 25839770010610211691681108530048232609445210 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 149728) _]
  decide +kernel

/-- The direct score at 149728 follows by removing the gains through 150367. -/
theorem entry_0_149728 :
    directScore midRow0 3 149728 = 53412630057324698148702885651493258478634078611 := by
  exact entry_back entry_0_150367 (by decide) gain_149728 (by decide +kernel)

private theorem gain_149111 :
    directGain midRow0 149111 149728 = 25504796930569127699967227157907336911095453 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 149111) _]
  decide +kernel

/-- The direct score at 149111 follows by removing the gains through 149728. -/
theorem entry_0_149111 :
    directScore midRow0 3 149111 = 53310610869602421637903016742861629130989696799 := by
  exact entry_back entry_0_149728 (by decide) gain_149111 (by decide +kernel)

private theorem gain_148540 :
    directGain midRow0 148540 149111 = 24674052899520723565641345897828187404129158 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 148540) _]
  decide +kernel

/-- The direct score at 148540 follows by removing the gains through 149111. -/
theorem entry_0_148540 :
    directScore midRow0 3 148540 = 53211914658004338743640451359270316381373180167 := by
  exact entry_back entry_0_149111 (by decide) gain_148540 (by decide +kernel)

private theorem gain_147931 :
    directGain midRow0 147931 148540 = 22891050564464310902230590085917369610787722 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 147931) _]
  decide +kernel

/-- The direct score at 147931 follows by removing the gains through 148540. -/
theorem entry_0_147931 :
    directScore midRow0 3 147931 = 53120350455746481500031528998926646902930029279 := by
  exact entry_back entry_0_148540 (by decide) gain_147931 (by decide +kernel)

private theorem gain_147320 :
    directGain midRow0 147320 147931 = 24454626463657130176690760673281362925135812 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 147320) _]
  decide +kernel

/-- The direct score at 147320 follows by removing the gains through 147931. -/
theorem entry_0_147320 :
    directScore midRow0 3 147320 = 53022531949891852979324765956233521451229486031 := by
  exact entry_back entry_0_147931 (by decide) gain_147320 (by decide +kernel)

private theorem gain_146731 :
    directGain midRow0 146731 147320 = 24574204192083260014027046721639652529239315 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 146731) _]
  decide +kernel

/-- The direct score at 146731 follows by removing the gains through 147320. -/
theorem entry_0_146731 :
    directScore midRow0 3 146731 = 52924235133123519939268657769346962841112528771 := by
  exact entry_back entry_0_147320 (by decide) gain_146731 (by decide +kernel)

private theorem gain_146105 :
    directGain midRow0 146105 146731 = 23734845275814365856695569913460857410954886 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 146105) _]
  decide +kernel

/-- The direct score at 146105 follows by removing the gains through 146731. -/
theorem entry_0_146105 :
    directScore midRow0 3 146105 = 52829295752020262475841875489693119411468709227 := by
  exact entry_back entry_0_146731 (by decide) gain_146105 (by decide +kernel)

private theorem gain_145537 :
    directGain midRow0 145537 146105 = 25314569433211051044805653449712526705120193 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 145537) _]
  decide +kernel

/-- The direct score at 145537 follows by removing the gains through 146105. -/
theorem entry_0_145537 :
    directScore midRow0 3 145537 = 52728037474287418271662652875894269304648228455 := by
  exact entry_back entry_0_146105 (by decide) gain_145537 (by decide +kernel)

private theorem gain_144968 :
    directGain midRow0 144968 145537 = 22989637112707731440527492220852974410800568 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 144968) _]
  decide +kernel

/-- The direct score at 144968 follows by removing the gains through 145537. -/
theorem entry_0_144968 :
    directScore midRow0 3 144968 = 52636078925836587345900542907010857407005026183 := by
  exact entry_back entry_0_145537 (by decide) gain_144968 (by decide +kernel)

private theorem gain_144408 :
    directGain midRow0 144408 144968 = 23105035795403388478360739119325029853677118 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 144408) _]
  decide +kernel

/-- The direct score at 144408 follows by removing the gains through 144968. -/
theorem entry_0_144408 :
    directScore midRow0 3 144408 = 52543658782654973791987099950533557287590317711 := by
  exact entry_back entry_0_144968 (by decide) gain_144408 (by decide +kernel)

private theorem gain_143799 :
    directGain midRow0 143799 144408 = 22726011458862133382423606541099338326279886 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 143799) _]
  decide +kernel

/-- The direct score at 143799 follows by removing the gains through 144408. -/
theorem entry_0_143799 :
    directScore midRow0 3 143799 = 52452754736819525258457405524369159934285198167 := by
  exact entry_back entry_0_144408 (by decide) gain_143799 (by decide +kernel)

private theorem gain_143236 :
    directGain midRow0 143236 143799 = 24828038272503615585155158622310188074281708 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 143236) _]
  decide +kernel

/-- The direct score at 143236 follows by removing the gains through 143799. -/
theorem entry_0_143236 :
    directScore midRow0 3 143236 = 52353442583729510796116784889879919181988071335 := by
  exact entry_back entry_0_143799 (by decide) gain_143236 (by decide +kernel)

private theorem gain_142586 :
    directGain midRow0 142586 143236 = 22965804595690911267242172005854354789073156 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 142586) _]
  decide +kernel

/-- The direct score at 142586 follows by removing the gains through 143236. -/
theorem entry_0_142586 :
    directScore midRow0 3 142586 = 52261579365346747151047816201856501762831778711 := by
  exact entry_back entry_0_143236 (by decide) gain_142586 (by decide +kernel)

private theorem gain_141933 :
    directGain midRow0 141933 142586 = 26604210324035785965284435582545156726083100 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 141933) _]
  decide +kernel

/-- The direct score at 141933 follows by removing the gains through 142586. -/
theorem entry_0_141933 :
    directScore midRow0 3 141933 = 52155162524050604007186678459526321135927446311 := by
  exact entry_back entry_0_142586 (by decide) gain_141933 (by decide +kernel)

private theorem gain_141316 :
    directGain midRow0 141316 141933 = 26743117499916866738828255352658236701213600 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 141316) _]
  decide +kernel

/-- The direct score at 141316 follows by removing the gains through 141933. -/
theorem entry_0_141316 :
    directScore midRow0 3 141316 = 52048190054050936540231365438115688189122591911 := by
  exact entry_back entry_0_141933 (by decide) gain_141316 (by decide +kernel)

private theorem gain_140747 :
    directGain midRow0 140747 141316 = 25359791615694340149044064980241101255646976 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 140747) _]
  decide +kernel

/-- The direct score at 140747 follows by removing the gains through 141316. -/
theorem entry_0_140747 :
    directScore midRow0 3 140747 = 51946750887588159179635189178194723784100004007 := by
  exact entry_back entry_0_141316 (by decide) gain_140747 (by decide +kernel)

private theorem gain_140251 :
    directGain midRow0 140251 140747 = 23438540907251863956696588755748043227021280 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 140251) _]
  decide +kernel

/-- The direct score at 140251 follows by removing the gains through 140747. -/
theorem entry_0_140251 :
    directScore midRow0 3 140251 = 51852996723959151723808402823171731611191918887 := by
  exact entry_back entry_0_140747 (by decide) gain_140251 (by decide +kernel)

private theorem gain_139753 :
    directGain midRow0 139753 140251 = 20468107227822563725168365309914905870349840 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 139753) _]
  decide +kernel

/-- The direct score at 139753 follows by removing the gains through 140251. -/
theorem entry_0_139753 :
    directScore midRow0 3 139753 = 51771124295047861468907729361932071987710519527 := by
  exact entry_back entry_0_140251 (by decide) gain_139753 (by decide +kernel)

private theorem gain_139317 :
    directGain midRow0 139317 139753 = 20553269861011216419138898651461373187283472 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 139317) _]
  decide +kernel

/-- The direct score at 139317 follows by removing the gains through 139753. -/
theorem entry_0_139317 :
    directScore midRow0 3 139317 = 51688911215603816603231173767326226494961385639 := by
  exact entry_back entry_0_139753 (by decide) gain_139317 (by decide +kernel)

private theorem gain_138855 :
    directGain midRow0 138855 139317 = 18053243734148075095127336891775539246277984 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 138855) _]
  decide +kernel

/-- The direct score at 138855 follows by removing the gains through 139317. -/
theorem entry_0_138855 :
    directScore midRow0 3 138855 = 51616698240667224302850664419759124337976273703 := by
  exact entry_back entry_0_139317 (by decide) gain_138855 (by decide +kernel)

private theorem gain_138417 :
    directGain midRow0 138417 138855 = 19163619233444017850821365295605617052613746 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 138417) _]
  decide +kernel

/-- The direct score at 138417 follows by removing the gains through 138855. -/
theorem entry_0_138417 :
    directScore midRow0 3 138417 = 51540043763733448231447378958576701869765818719 := by
  exact entry_back entry_0_138855 (by decide) gain_138417 (by decide +kernel)

private theorem gain_138028 :
    directGain midRow0 138028 138417 = 18190177581913496714780769710240734887352542 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 138028) _]
  decide +kernel

/-- The direct score at 138028 follows by removing the gains through 138417. -/
theorem entry_0_138028 :
    directScore midRow0 3 138028 = 51467283053405794244588255879735738930216408551 := by
  exact entry_back entry_0_138417 (by decide) gain_138028 (by decide +kernel)

private theorem gain_137626 :
    directGain midRow0 137626 138028 = 16166640163774468099921352168021488321998706 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 137626) _]
  decide +kernel

/-- The direct score at 137626 follows by removing the gains through 138028. -/
theorem entry_0_137626 :
    directScore midRow0 3 137626 = 51402616492750696372188570471063652976928413727 := by
  exact entry_back entry_0_138028 (by decide) gain_137626 (by decide +kernel)

private theorem gain_137249 :
    directGain midRow0 137249 137626 = 16745602458341970927054727013596693366066358 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 137249) _]
  decide +kernel

/-- The direct score at 137249 follows by removing the gains through 137626. -/
theorem entry_0_137249 :
    directScore midRow0 3 137249 = 51335634082917328488480351563009266203464148295 := by
  exact entry_back entry_0_137626 (by decide) gain_137249 (by decide +kernel)

private theorem gain_136883 :
    directGain midRow0 136883 137249 = 15748168449580374665611941982293414745417650 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 136883) _]
  decide +kernel

/-- The direct score at 136883 follows by removing the gains through 137249. -/
theorem entry_0_136883 :
    directScore midRow0 3 136883 = 51272641409119006989817903795080092544482477695 := by
  exact entry_back entry_0_137249 (by decide) gain_136883 (by decide +kernel)

private theorem gain_136542 :
    directGain midRow0 136542 136883 = 15270113714649053176368325327250479998696490 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 136542) _]
  decide +kernel

/-- The direct score at 136542 follows by removing the gains through 136883. -/
theorem entry_0_136542 :
    directScore midRow0 3 136542 = 51211560954260410777112430493771090624487691735 := by
  exact entry_back entry_0_136883 (by decide) gain_136542 (by decide +kernel)

private theorem gain_136328 :
    directGain midRow0 136328 136542 = 14252319275945637275714348539259840328465200 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 136328) _]
  decide +kernel

/-- The direct score at 136328 follows by removing the gains through 136542. -/
theorem entry_0_136328 :
    directScore midRow0 3 136328 = 51154551677156628228009573099614051263173830935 := by
  exact entry_back entry_0_136542 (by decide) gain_136328 (by decide +kernel)

private theorem gain_136138 :
    directGain midRow0 136138 136328 = 8989217133017187132276550497075066711305900 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 136138) _]
  decide +kernel

/-- The direct score at 136138 follows by removing the gains through 136328. -/
theorem entry_0_136138 :
    directScore midRow0 3 136138 = 51118594808624559479480466897625750996328607335 := by
  exact entry_back entry_0_136328 (by decide) gain_136138 (by decide +kernel)

private theorem gain_135923 :
    directGain midRow0 135923 136138 = 7945614443210893082684555597699329037142484 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 135923) _]
  decide +kernel

/-- The direct score at 135923 follows by removing the gains through 136138. -/
theorem entry_0_135923 :
    directScore midRow0 3 135923 = 51086812350851715907149728675234953680180037399 := by
  exact entry_back entry_0_136138 (by decide) gain_135923 (by decide +kernel)

private theorem gain_135720 :
    directGain midRow0 135720 135923 = 9022242292708573071888376491942754548216566 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 135720) _]
  decide +kernel

/-- The direct score at 135720 follows by removing the gains through 135923. -/
theorem entry_0_135720 :
    directScore midRow0 3 135720 = 51050723381680881614862175169267182661987171135 := by
  exact entry_back entry_0_135923 (by decide) gain_135720 (by decide +kernel)

private theorem gain_135581 :
    directGain midRow0 135581 135720 = 8504922345730932798773940321198460571469178 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 135581) _]
  decide +kernel

/-- The direct score at 135581 follows by removing the gains through 135720. -/
theorem entry_0_135581 :
    directScore midRow0 3 135581 = 51016703692297957883667079407982388819701294423 := by
  exact entry_back entry_0_135720 (by decide) gain_135581 (by decide +kernel)

private theorem gain_135454 :
    directGain midRow0 135454 135581 = 5853825428688253409274623951962777150682684 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 135454) _]
  decide +kernel

/-- The direct score at 135454 follows by removing the gains through 135581. -/
theorem entry_0_135454 :
    directScore midRow0 3 135454 = 50993288390583204870029980912174537711098563687 := by
  exact entry_back entry_0_135581 (by decide) gain_135454 (by decide +kernel)

private theorem gain_135352 :
    directGain midRow0 135352 135454 = 5326462247167715662806574880641921284536518 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 135352) _]
  decide +kernel

/-- The direct score at 135352 follows by removing the gains through 135454. -/
theorem entry_0_135352 :
    directScore midRow0 3 135352 = 50971982541594534007378754612651970025960417615 := by
  exact entry_back entry_0_135454 (by decide) gain_135352 (by decide +kernel)

private theorem gain_135276 :
    directGain midRow0 135276 135352 = 4264695100171068489357483313017104457860792 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 135276) _]
  decide +kernel

/-- The direct score at 135276 follows by removing the gains through 135352. -/
theorem entry_0_135276 :
    directScore midRow0 3 135276 = 50954923761193849733421324679399901608128974447 := by
  exact entry_back entry_0_135352 (by decide) gain_135276 (by decide +kernel)

private theorem gain_135200 :
    directGain midRow0 135200 135276 = 3200644041087987741731281298910346418423302 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 135200) _]
  decide +kernel

/-- The direct score at 135200 follows by removing the gains through 135276. -/
theorem entry_0_135200 :
    directScore midRow0 3 135200 = 50942121185029497782454399554204260222455281239 := by
  exact entry_back entry_0_135276 (by decide) gain_135200 (by decide +kernel)

private theorem gain_135124 :
    directGain midRow0 135124 135200 = 3202439078915480117920680824889839361806966 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 135124) _]
  decide +kernel

/-- The direct score at 135124 follows by removing the gains through 135200. -/
theorem entry_0_135124 :
    directScore midRow0 3 135124 = 50929311428713835861982716830904700865008053375 := by
  exact entry_back entry_0_135200 (by decide) gain_135124 (by decide +kernel)

private theorem gain_135048 :
    directGain midRow0 135048 135124 = 3204928318049401830344078115034298245462992 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 135048) _]
  decide +kernel

/-- The direct score at 135048 follows by removing the gains through 135124. -/
theorem entry_0_135048 :
    directScore midRow0 3 135048 = 50916491715441638254661340518444563672026201407 := by
  exact entry_back entry_0_135124 (by decide) gain_135048 (by decide +kernel)

private theorem gain_134997 :
    directGain midRow0 134997 135048 = 3206707958914457015987805281051856574138884 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134997) _]
  decide +kernel

/-- The direct score at 134997 follows by removing the gains through 135048. -/
theorem entry_0_134997 :
    directScore midRow0 3 134997 = 50903664883605980426597389297320356245729645871 := by
  exact entry_back entry_0_135048 (by decide) gain_134997 (by decide +kernel)

private theorem gain_134921 :
    directGain midRow0 134921 134997 = 2139052146712912767699475682164466636766758 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134921) _]
  decide +kernel

/-- The direct score at 134921 follows by removing the gains through 134997. -/
theorem entry_0_134921 :
    directScore midRow0 3 134921 = 50895108675019128775526591394591698379182578839 := by
  exact entry_back entry_0_134997 (by decide) gain_134921 (by decide +kernel)

private theorem gain_134857 :
    directGain midRow0 134857 134921 = 3210177767832575652855640444265687248299706 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134857) _]
  decide +kernel

/-- The direct score at 134857 follows by removing the gains through 134921. -/
theorem entry_0_134857 :
    directScore midRow0 3 134857 = 50882267963947798472915168832814635630189380015 := by
  exact entry_back entry_0_134921 (by decide) gain_134857 (by decide +kernel)

private theorem gain_134793 :
    directGain midRow0 134793 134857 = 2676496903988702174696791274336768999184514 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134793) _]
  decide +kernel

/-- The direct score at 134793 follows by removing the gains through 134857. -/
theorem entry_0_134793 :
    directScore midRow0 3 134793 = 50871561976331843664216381667717288554192641959 := by
  exact entry_back entry_0_134857 (by decide) gain_134793 (by decide +kernel)

private theorem gain_134717 :
    directGain midRow0 134717 134793 = 2678376197290107645092184260565772914616164 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134717) _]
  decide +kernel

/-- The direct score at 134717 follows by removing the gains through 134793. -/
theorem entry_0_134717 :
    directScore midRow0 3 134717 = 50860848471542683233636012930675025462534177303 := by
  exact entry_back entry_0_134793 (by decide) gain_134717 (by decide +kernel)

private theorem gain_134653 :
    directGain midRow0 134653 134717 = 3216088560607808729475491318694232710356530 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134653) _]
  decide +kernel

/-- The direct score at 134653 follows by removing the gains through 134717. -/
theorem entry_0_134653 :
    directScore midRow0 3 134653 = 50847984117300251998718110965400248531692751183 := by
  exact entry_back entry_0_134717 (by decide) gain_134653 (by decide +kernel)

private theorem gain_134590 :
    directGain midRow0 134590 134653 = 2681961363460779177983154401165228772152568 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134590) _]
  decide +kernel

/-- The direct score at 134590 follows by removing the gains through 134653. -/
theorem entry_0_134590 :
    directScore midRow0 3 134590 = 50837256271846408882006178347795587616604140911 := by
  exact entry_back entry_0_134653 (by decide) gain_134590 (by decide +kernel)

private theorem gain_134501 :
    directGain midRow0 134501 134590 = 2683552569912311888263224315998530959265380 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134501) _]
  decide +kernel

/-- The direct score at 134501 follows by removing the gains through 134590. -/
theorem entry_0_134501 :
    directScore midRow0 3 134501 = 50826522061566759634453125450531593492767079391 := by
  exact entry_back entry_0_134590 (by decide) gain_134501 (by decide +kernel)

private theorem gain_134386 :
    directGain midRow0 134386 134501 = 3760320258909933581665746927548977376538496 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134386) _]
  decide +kernel

/-- The direct score at 134386 follows by removing the gains through 134501. -/
theorem entry_0_134386 :
    directScore midRow0 3 134386 = 50811480780531119900126462462821397583260925407 := by
  exact entry_back entry_0_134501 (by decide) gain_134386 (by decide +kernel)

private theorem gain_134322 :
    directGain midRow0 134322 134386 = 4838354650484703196330318734581395437467730 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134322) _]
  decide +kernel

/-- The direct score at 134322 follows by removing the gains through 134386. -/
theorem entry_0_134322 :
    directScore midRow0 3 134322 = 50792127361929181087341141187883072001511054487 := by
  exact entry_back entry_0_134386 (by decide) gain_134322 (by decide +kernel)

private theorem gain_134258 :
    directGain midRow0 134258 134322 = 2689626162010115157523555131466500691338344 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134258) _]
  decide +kernel

/-- The direct score at 134258 follows by removing the gains through 134322. -/
theorem entry_0_134258 :
    directScore midRow0 3 134258 = 50781368857281140626711046967357205998745701111 := by
  exact entry_back entry_0_134322 (by decide) gain_134258 (by decide +kernel)

private theorem gain_134207 :
    directGain midRow0 134207 134258 = 2690779004454752156304608170107172686794748 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134207) _]
  decide +kernel

/-- The direct score at 134207 follows by removing the gains through 134258. -/
theorem entry_0_134207 :
    directScore midRow0 3 134207 = 50770605741263321618085828534676777307998522119 := by
  exact entry_back entry_0_134258 (by decide) gain_134207 (by decide +kernel)

private theorem gain_134169 :
    directGain midRow0 134169 134207 = 2153479814456732854307741967623908483777650 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134169) _]
  decide +kernel

/-- The direct score at 134169 follows by removing the gains through 134207. -/
theorem entry_0_134169 :
    directScore midRow0 3 134169 = 50761991822005494686668597566806281674063411519 := by
  exact entry_back entry_0_134207 (by decide) gain_134169 (by decide +kernel)

private theorem gain_134105 :
    directGain midRow0 134105 134169 = 1615660901054157956225070932636891061394734 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134105) _]
  decide +kernel

/-- The direct score at 134105 follows by removing the gains through 134169. -/
theorem entry_0_134105 :
    directScore midRow0 3 134105 = 50755529178401278054843697283075734109817832583 := by
  exact entry_back entry_0_134169 (by decide) gain_134105 (by decide +kernel)

private theorem gain_134067 :
    directGain midRow0 134067 134105 = 2694241673192882783584329709707435824528582 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134067) _]
  decide +kernel

/-- The direct score at 134067 follows by removing the gains through 134105. -/
theorem entry_0_134067 :
    directScore midRow0 3 134067 = 50744752211708506523709359964236904366519718255 := by
  exact entry_back entry_0_134105 (by decide) gain_134067 (by decide +kernel)

private theorem gain_134041 :
    directGain midRow0 134041 134067 = 1617005319152285583753090814247374951044708 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134041) _]
  decide +kernel

/-- The direct score at 134041 follows by removing the gains through 134067. -/
theorem entry_0_134041 :
    directScore midRow0 3 134041 = 50738284190431897381374347600979914866715539423 := by
  exact entry_back entry_0_134067 (by decide) gain_134041 (by decide +kernel)

private theorem gain_134016 :
    directGain midRow0 134016 134041 = 1078164610889226976583357928204811397724118 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 134016) _]
  decide +kernel

/-- The direct score at 134016 follows by removing the gains through 134041. -/
theorem entry_0_134016 :
    directScore midRow0 3 134016 = 50733971531988340473468014169267095621124642951 := by
  exact entry_back entry_0_134041 (by decide) gain_134016 (by decide +kernel)

private theorem gain_133990 :
    directGain midRow0 133990 134016 = 1078543724211368453164136961115222964059046 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133990) _]
  decide +kernel

/-- The direct score at 133990 follows by removing the gains through 134016. -/
theorem entry_0_133990 :
    directScore midRow0 3 133990 = 50729657357091494999655357621422634729268406767 := by
  exact entry_back entry_0_134016 (by decide) gain_133990 (by decide +kernel)

private theorem gain_133978 :
    directGain midRow0 133978 133990 = 1078695422244680496270972858217816020428478 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133978) _]
  decide +kernel

/-- The direct score at 133978 follows by removing the gains through 133990. -/
theorem entry_0_133978 :
    directScore midRow0 3 133978 = 50725342575402516277670273729989763465186692855 := by
  exact entry_back entry_0_133990 (by decide) gain_133978 (by decide +kernel)

private theorem gain_133965 :
    directGain midRow0 133965 133978 = 539409349804518881955017093983892296835846 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133965) _]
  decide +kernel

/-- The direct score at 133965 follows by removing the gains through 133978. -/
theorem entry_0_133965 :
    directScore midRow0 3 133965 = 50723184938003298202142453661613827895999349471 := by
  exact entry_back entry_0_133978 (by decide) gain_133965 (by decide +kernel)

private theorem gain_133952 :
    directGain midRow0 133952 133965 = 539428317581334194967545434376594669474062 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133952) _]
  decide +kernel

/-- The direct score at 133952 follows by removing the gains through 133965. -/
theorem entry_0_133952 :
    directScore midRow0 3 133952 = 50721027224732972865362583479876321517321453223 := by
  exact entry_back entry_0_133965 (by decide) gain_133952 (by decide +kernel)

private theorem gain_133939 :
    directGain midRow0 133939 133952 = 539494712285056235052121868869664092439590 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133939) _]
  decide +kernel

/-- The direct score at 133939 follows by removing the gains through 133952. -/
theorem entry_0_133939 :
    directScore midRow0 3 133939 = 50718869245883832640422374992400842860951694863 := by
  exact entry_back entry_0_133952 (by decide) gain_133939 (by decide +kernel)

private theorem gain_133914 :
    directGain midRow0 133914 133939 = 539637025868931191834930876824864553588956 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133914) _]
  decide +kernel

/-- The direct score at 133914 follows by removing the gains through 133939. -/
theorem entry_0_133914 :
    directScore midRow0 3 133914 = 50716710697780356915655035268893543402737339039 := by
  exact entry_back entry_0_133939 (by decide) gain_133914 (by decide +kernel)

private theorem gain_133863 :
    directGain midRow0 133863 133914 = 1079691698745774938408759062140011404759860 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133863) _]
  decide +kernel

/-- The direct score at 133863 follows by removing the gains through 133914. -/
theorem entry_0_133863 :
    directScore midRow0 3 133863 = 50712391930985373815901400232644983357118299599 := by
  exact entry_back entry_0_133914 (by decide) gain_133863 (by decide +kernel)

private theorem gain_133811 :
    directGain midRow0 133811 133863 = 2160143181065641936219152557551253502374330 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133811) _]
  decide +kernel

/-- The direct score at 133811 follows by removing the gains through 133863. -/
theorem entry_0_133811 :
    directScore midRow0 3 133811 = 50703751358261111248156523622414778343108802279 := by
  exact entry_back entry_0_133863 (by decide) gain_133811 (by decide +kernel)

private theorem gain_133735 :
    directGain midRow0 133735 133811 = 2160988865092380397804071377565171646022626 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133735) _]
  decide +kernel

/-- The direct score at 133735 follows by removing the gains through 133811. -/
theorem entry_0_133735 :
    directScore midRow0 3 133735 = 50695107402800741726565307336904517656524711775 := by
  exact entry_back entry_0_133811 (by decide) gain_133735 (by decide +kernel)

private theorem gain_133696 :
    directGain midRow0 133696 133735 = 3243637095928946989691036938098231434647892 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133696) _]
  decide +kernel

/-- The direct score at 133696 follows by removing the gains through 133735. -/
theorem entry_0_133696 :
    directScore midRow0 3 133696 = 50682132854417025938606543189152124730786120207 := by
  exact entry_back entry_0_133735 (by decide) gain_133696 (by decide +kernel)

private theorem gain_133658 :
    directGain midRow0 133658 133696 = 1622351434494687865071396988789987607558730 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133658) _]
  decide +kernel

/-- The direct score at 133658 follows by removing the gains through 133696. -/
theorem entry_0_133658 :
    directScore midRow0 3 133658 = 50675643448679047187146257601196964780355885287 := by
  exact entry_back entry_0_133696 (by decide) gain_133658 (by decide +kernel)

private theorem gain_133632 :
    directGain midRow0 133632 133658 = 1622798874775543660875372712532774600570276 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133632) _]
  decide +kernel

/-- The direct score at 133632 follows by removing the gains through 133658. -/
theorem entry_0_133632 :
    directScore midRow0 3 133632 = 50669152253179945012502756110346833681953604183 := by
  exact entry_back entry_0_133658 (by decide) gain_133632 (by decide +kernel)

private theorem gain_133594 :
    directGain midRow0 133594 133632 = 1082173863921355421708194443821161772864942 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133594) _]
  decide +kernel

/-- The direct score at 133594 follows by removing the gains through 133632. -/
theorem entry_0_133594 :
    directScore midRow0 3 133594 = 50664823557724259590815923332571549034862144415 := by
  exact entry_back entry_0_133632 (by decide) gain_133594 (by decide +kernel)

private theorem gain_133556 :
    directGain midRow0 133556 133594 = 1623875354044572108345044598329200768294242 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133556) _]
  decide +kernel

/-- The direct score at 133556 follows by removing the gains through 133594. -/
theorem entry_0_133556 :
    directScore midRow0 3 133556 = 50658328056308081302382543154178232231788967447 := by
  exact entry_back entry_0_133594 (by decide) gain_133556 (by decide +kernel)

private theorem gain_133517 :
    directGain midRow0 133517 133556 = 1624399674920451477841833123846943808684624 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133517) _]
  decide +kernel

/-- The direct score at 133517 follows by removing the gains through 133556. -/
theorem entry_0_133517 :
    directScore midRow0 3 133517 = 50651830457608399496471175821682844456554228951 := by
  exact entry_back entry_0_133556 (by decide) gain_133517 (by decide +kernel)

private theorem gain_133479 :
    directGain midRow0 133479 133517 = 1625019630413712597372011433729454354964330 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133479) _]
  decide +kernel

/-- The direct score at 133479 follows by removing the gains through 133517. -/
theorem entry_0_133479 :
    directScore midRow0 3 133479 = 50645330379086744646081687775947926639134371631 := by
  exact entry_back entry_0_133517 (by decide) gain_133479 (by decide +kernel)

private theorem gain_133428 :
    directGain midRow0 133428 133479 = 1625668563767969083627046997657661812999832 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 133428) _]
  decide +kernel

/-- The direct score at 133428 follows by removing the gains through 133479. -/
theorem entry_0_133428 :
    directScore midRow0 3 133428 = 50638827704831672769747179587957295991882372303 := by
  exact entry_back entry_0_133479 (by decide) gain_133428 (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
