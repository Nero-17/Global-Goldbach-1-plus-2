import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G366 and Blocks.VerifiedGroups.V366. -/
namespace Ideal.G366

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4204560528163160,4225583330803975,29,343506⟩
def heads : Array DesignQuote := #[
  ⟨1,4,6978931542711394438,2328669417191895444,6501587520915409633196219⟩,
  ⟨1,5,13520739012785476803,3688587908859078478,6039464878497402575934723⟩,
  ⟨2,5,17402427384340791937,4171435373316190657,5927918033775814665561259⟩,
  ⟨2,6,31712422724539056819,6553966730767938012,5578338190050123982158704⟩,
  ⟨2,7,51144341681057656879,9616075334476965879,5297479170304697279254088⟩,
  ⟨2,8,76553947882152343150,13414540212376773854,5089415331692514634742545⟩,
  ⟨3,8,115500237307162244129,17492744537583605537,5021796093164723045675514⟩,
  ⟨4,8,170916904321747236026,22563152247151698087,5005687292198774033997528⟩,
  ⟨5,8,231886723585902566527,27475319526169140381,5000933875520297276453204⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17892588133,641568099⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16702088748,563341838⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13924317186,399296842⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12535472264,327825046⟩,
  ⟨22,24,8,.progression 5,11940262809,299432902⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10905133119,253276442⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86384603428 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9651068420,202872125⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8656498861,167227476⟩,
  ⟨35,66,7,.progression 5,8371345307,157763195⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7612553422,133020189⟩,
  ⟨70,72,7,.progression 4,7177554312,119843238⟩,
  ⟨72,75,7,.progression 4,6980324544,114156121⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6445428555,99434571⟩,
  ⟨79,80,7,.progression 3,6133277430,90964180⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5715389328,80247622⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67908968896 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5241567132,69042361⟩,
  ⟨84,85,7,.progression 2,9969965073,126341442⟩,
  ⟨85,86,7,.progression 2,9414813161,113958368⟩,
  ⟨86,87,7,.progression 2,4498453891,52550175⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7880176011,83078526⟩,
  ⟨90,91,7,.progression 1,3709578477,37404453⟩,
  ⟨91,92,7,.progression 1,3655457421,36464733⟩,
  ⟨92,93,7,.progression 1,6777242871,64154560⟩,
  ⟨93,94,7,.progression 0,3237878357,29607894⟩,
  ⟨94,95,7,.progression 0,3119399164,27707395⟩,
  ⟨95,96,7,.progression 0,5983619779,51482850⟩,
  ⟨96,97,7,.progression 0,5651512060,46600440⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10441110913,81422622⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80400590129 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 0,2412620476,17865334⟩,
  ⟨129,130,6,.progression 12,6751898701,47564337⟩,
  ⟨130,131,6,.progression 12,6431460414,43657594⟩,
  ⟨131,132,6,.progression 12,2030491218,13241467⟩,
  ⟨132,133,6,.progression 12,3922057272,24952821⟩,
  ⟨133,134,6,.progression 12,5619037574,34634339⟩,
  ⟨134,135,6,.progression 12,3618199788,21788491⟩,
  ⟨135,136,6,.progression 12,1741480238,10231422⟩,
  ⟨136,137,6,.progression 12,6548346711,37060010⟩,
  ⟨137,138,6,.progression 12,1544135463,8454406⟩,
  ⟨138,139,6,.progression 12,4455287471,23896521⟩,
  ⟨139,140,6,.progression 12,4267855265,22410164⟩,
  ⟨140,141,6,.progression 12,4060337818,20844036⟩,
  ⟨141,142,6,.progression 12,3885130684,19586200⟩,
  ⟨142,143,6,.progression 11,3695424949,18210512⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61348161696 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4703502069,22510547⟩,
  ⟨144,145,6,.progression 11,5591641997,25974547⟩,
  ⟨145,146,6,.progression 11,3176786061,14316002⟩,
  ⟨146,147,6,.progression 11,3065887439,13565090⟩,
  ⟨147,148,6,.progression 11,2925863877,12656589⟩,
  ⟨148,149,6,.progression 11,2785366872,11791257⟩,
  ⟨149,150,6,.progression 11,4456628653,18562222⟩,
  ⟨150,151,6,.progression 11,5092071941,20845229⟩,
  ⟨151,152,6,.progression 11,4027386647,16229875⟩,
  ⟨152,153,6,.progression 11,3866406903,15421979⟩,
  ⟨153,154,6,.progression 11,2946882594,11639770⟩,
  ⟨154,155,6,.progression 11,4208904180,16504877⟩,
  ⟨155,156,6,.progression 11,2697636974,10537964⟩,
  ⟨156,157,6,.progression 10,4474609628,17354304⟩,
  ⟨157,158,6,.progression 10,3061252883,11680039⟩,
  ⟨158,159,6,.progression 10,3527702022,13277026⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60861398057 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3359582812,12467251⟩,
  ⟨160,161,6,.progression 10,3739587829,13724274⟩,
  ⟨161,162,5,.progression 10,4584016038,16684005⟩,
  ⟨162,163,5,.progression 10,3880578414,14047674⟩,
  ⟨163,192,5,.progression 10,2786582237,10062285⟩,
  ⟨192,193,5,.progression 10,3539917644,12780853⟩,
  ⟨193,194,5,.progression 10,3385135720,12250628⟩,
  ⟨194,195,5,.progression 10,3666683706,13319846⟩,
  ⟨195,196,5,.progression 10,2317047539,8487903⟩,
  ⟨196,197,5,.progression 10,5146617648,19055036⟩,
  ⟨197,198,5,.progression 10,3156770488,11837666⟩,
  ⟨198,199,5,.progression 10,4362086373,16593612⟩,
  ⟨199,200,5,.progression 10,3191531091,12371197⟩,
  ⟨200,201,5,.progression 10,3060357029,12076251⟩,
  ⟨201,202,5,.progression 10,3213012267,12960170⟩,
  ⟨202,256,5,.progression 10,3074445970,12686850⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56675358306 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4008585198,16961585⟩,
  ⟨257,258,5,.progression 10,2820807724,12234214⟩,
  ⟨258,260,5,.progression 10,3663382254,16391257⟩,
  ⟨260,261,5,.progression 10,3968895575,18308596⟩,
  ⟨261,262,5,.progression 10,2904516158,13824717⟩,
  ⟨262,264,5,.progression 10,2988504148,14716296⟩,
  ⟨264,265,5,.progression 10,4706051813,23948469⟩,
  ⟨265,266,5,.progression 10,2930766402,15478651⟩,
  ⟨266,267,5,.progression 10,3366758467,18439057⟩,
  ⟨267,269,5,.progression 10,2683721997,15268938⟩,
  ⟨269,270,5,.progression 10,3609920694,21274261⟩,
  ⟨270,271,5,.progression 10,3613502138,22187415⟩,
  ⟨271,273,5,.progression 10,3472182685,22117698⟩,
  ⟨273,274,4,.progression 10,3616779264,24063414⟩,
  ⟨274,275,4,.progression 10,3316146524,23018592⟩,
  ⟨275,277,4,.progression 10,3316319723,23992174⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 55289066098 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3303394751,24977371⟩,
  ⟨278,279,4,.progression 10,3291024435,25976193⟩,
  ⟨279,281,4,.progression 10,3629373224,29988142⟩,
  ⟨281,282,4,.progression 10,3019489002,26013297⟩,
  ⟨282,283,4,.progression 10,3557546690,32060820⟩,
  ⟨283,284,4,.progression 10,3307517010,31110973⟩,
  ⟨284,286,4,.progression 10,3382905316,33182579⟩,
  ⟨286,287,3,.progression 9,3725046375,38268706⟩,
  ⟨287,288,3,.progression 9,3185240349,34237968⟩,
  ⟨288,290,3,.progression 9,3591159976,40297045⟩,
  ⟨290,291,3,.progression 9,2839774950,33273570⟩,
  ⟨291,320,3,.progression 9,3791748615,46440771⟩,
  ⟨320,322,3,.geometry,3155268068,38816647⟩,
  ⟨322,323,3,.geometry,3180344954,37118775⟩,
  ⟨323,325,3,.geometry,3773714718,41670987⟩,
  ⟨325,326,3,.geometry,3678595725,38299487⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 54963877489 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3461917656,34114732⟩,
  ⟨327,328,2,.geometry,3250632606,30398028⟩,
  ⟨328,330,2,.geometry,3296330485,29251254⟩,
  ⟨330,331,2,.geometry,3328194313,27969146⟩,
  ⟨331,332,2,.geometry,3239954298,25776672⟩,
  ⟨332,334,2,.geometry,3693586587,27861036⟩,
  ⟨334,335,2,.geometry,3436271983,24555885⟩,
  ⟨335,336,1,.geometry,3339010753,22602550⟩,
  ⟨336,340,1,.geometry,3242412029,20779893⟩,
  ⟨340,341,1,.geometry,3693444014,22441712⟩,
  ⟨341,345,1,.geometry,3538340893,20357599⟩,
  ⟨345,349,1,.geometry,3181558185,17311274⟩,
  ⟨349,352,1,.geometry,3448633731,17777406⟩,
  ⟨352,384,1,.geometry,3499308450,17082893⟩,
  ⟨384,389,1,.geometry,3204037790,14754593⟩,
  ⟨389,394,1,.geometry,3534372158,15424828⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54756465432 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3588722789,14775355⟩,
  ⟨398,402,1,.geometry,3606776242,14031832⟩,
  ⟨402,407,0,.geometry,3549587578,13050070⟩,
  ⟨407,411,0,.geometry,3285044191,11462271⟩,
  ⟨411,418,0,.geometry,3512169736,11597222⟩,
  ⟨418,452,0,.geometry,3341156099,10461770⟩,
  ⟨452,458,0,.geometry,3693932907,10941027⟩,
  ⟨458,463,0,.geometry,3340275340,9359820⟩,
  ⟨463,470,0,.geometry,3418823673,9067444⟩,
  ⟨470,475,0,.geometry,3849606281,9648081⟩,
  ⟨475,482,0,.geometry,3473218333,8229608⟩,
  ⟨482,516,0,.geometry,3542459529,7927996⟩,
  ⟨516,522,0,.geometry,3463652148,7330033⟩,
  ⟨522,528,0,.geometry,3502676905,7004630⟩,
  ⟨528,533,0,.geometry,3867294702,7294804⟩,
  ⟨533,540,0,.geometry,3411461636,6072806⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56605112858 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3505845148,5891013⟩,
  ⟨546,581,12,.geometry,3674148531,5842719⟩,
  ⟨581,589,12,.geometry,3678033847,5538605⟩,
  ⟨589,596,12,.geometry,3599454613,5130072⟩,
  ⟨596,604,12,.geometry,3740616054,5044930⟩,
  ⟨604,611,12,.geometry,3686505407,4708530⟩,
  ⟨611,647,12,.geometry,3546602016,4280991⟩,
  ⟨647,654,12,.geometry,3621777889,4135471⟩,
  ⟨654,662,12,.geometry,3576077439,3862433⟩,
  ⟨662,674,12,.geometry,3810908150,3888162⟩,
  ⟨674,716,12,.geometry,3681526027,3546787⟩,
  ⟨716,728,12,.geometry,3786819110,3443469⟩,
  ⟨728,769,12,.geometry,3734709151,3206734⟩,
  ⟨769,782,12,.geometry,3700220783,2995970⟩,
  ⟨782,795,12,.geometry,3879066340,2962223⟩,
  ⟨795,837,12,.geometry,3780206720,2722483⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 59069717817 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3818519712,2591230⟩,
  ⟨852,866,12,.geometry,3849513757,2459351⟩,
  ⟨866,910,12,.geometry,3858888008,2320741⟩,
  ⟨910,924,12,.geometry,3872481324,2191427⟩,
  ⟨924,968,12,.geometry,4029822262,2145348⟩,
  ⟨968,981,12,.geometry,3984860347,1993490⟩,
  ⟨981,1024,12,.geometry,4077370200,1915895⟩,
  ⟨1024,1037,12,.geometry,3981647250,1757971⟩,
  ⟨1037,1051,12,.geometry,4224196531,1749450⟩,
  ⟨1051,1097,12,.geometry,4091654587,1589807⟩,
  ⟨1097,1102,12,.geometry,702828679,262759⟩,
  ⟨1102,1155,12,.off,3407382870,0⟩,
  ⟨1155,1182,11,.off,4282470725,0⟩,
  ⟨1182,1238,11,.off,4264151377,0⟩,
  ⟨1238,1291,11,.off,4316880224,0⟩,
  ⟨1291,1345,11,.off,4267681151,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 61051326473 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4426434910,0⟩,
  ⟨1372,1377,11,.off,4357340534,0⟩,
  ⟨1377,1410,11,.off,4360948857,0⟩,
  ⟨1410,1415,11,.off,4501022566,0⟩,
  ⟨1415,1420,11,.off,4424113589,0⟩,
  ⟨1420,1425,11,.off,4581963167,0⟩,
  ⟨1425,1429,11,.off,4517330386,0⟩,
  ⟨1429,1433,11,.off,4550402544,0⟩,
  ⟨1433,1439,11,.off,4746996753,0⟩,
  ⟨1439,1443,11,.off,4811258510,0⟩,
  ⟨1443,1474,11,.off,2907983804,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 343506 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 343506 48185795620 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148309559025 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67908968896) (y := 80400590129) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234694162453 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86384603428) (y := 148309559025) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117536756363 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60861398057) (y := 56675358306) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178884918059 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61348161696) (y := 117536756363) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413579080512 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234694162453) (y := 178884918059) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 109720342921 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 54963877489) (y := 54756465432) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 165009409019 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 55289066098) (y := 109720342921) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 115674830675 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56605112858) (y := 59069717817) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_343506 (atoms : Atoms) : Ideal.Paid params 98458 343506 109237122093 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 343506)
    (x := 61051326473) (y := 48185795620) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_343506 (atoms : Atoms) : Ideal.Paid params 20670 343506 224911952768 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 343506)
    (x := 115674830675) (y := 109237122093) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_343506 atoms)

private theorem M1996_343506 (atoms : Atoms) : Ideal.Paid params 1996 343506 389921361787 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 343506)
    (x := 165009409019) (y := 224911952768) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_343506 atoms)

private theorem M29_343506 (atoms : Atoms) : Ideal.Paid params 29 343506 803500442299 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 343506)
    (x := 413579080512) (y := 389921361787) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_343506 atoms)

private theorem budget : ticks 196440317566 ≤ params.sharpMainLo - ticks 803500442299 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 196440317566 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 803500442299) (amount := 196440317566)
    valid logRange (M29_343506 atoms) budget

end Ideal.G366
