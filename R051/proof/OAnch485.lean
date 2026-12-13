import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G485 and Blocks.VerifiedGroups.V485. -/
namespace Ideal.G485

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨8286174170825005,8335891215849955,29,470096⟩
def heads : Array DesignQuote := #[
  ⟨1,4,4971324138154933075,1658788863315581809,6501587457822026275605060⟩,
  ⟨1,5,9631270454012268212,2627504144385705044,6039464819888597937388034⟩,
  ⟨2,5,12396326139336719318,2971452491372400485,5927917976249494545404614⟩,
  ⟨2,6,22589810468047017786,4668609010483175377,5578338135916233022313717⟩,
  ⟨2,7,36431810610330995866,6849851059095003425,5297479118896347696069748⟩,
  ⟨2,8,54531915256627964201,9555624231808233236,5089415282303279843165609⟩,
  ⟨3,8,82274651385493524336,12460665139304750400,5021796044431685917370465⟩,
  ⟨4,8,121749785546991090799,16072485597377063809,5005687243622061611236496⟩,
  ⟨5,8,165180615363538156234,19571586121058599345,5000933826989713455328111⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17883350979,634917151⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16692794314,556620855⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13914871744,394113084⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12525939564,322792358⟩,
  ⟨22,24,8,.progression 5,11930689894,294362209⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10895485322,248134878⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86294072352 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9641319908,197635040⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8646660841,161905313⟩,
  ⟨35,66,8,.progression 5,8361637401,152414293⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 5,7603536832,128600098⟩,
  ⟨70,72,8,.progression 5,7168932997,115944430⟩,
  ⟨72,75,8,.progression 4,6971881670,110327451⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,8,.progression 4,6437469135,95603303⟩,
  ⟨79,80,7,.progression 4,6125527045,87565702⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 4,5707591112,77397683⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67791950254 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5233711036,66413798⟩,
  ⟨84,85,7,.progression 3,9954185390,121501850⟩,
  ⟨85,86,7,.progression 3,9398957378,109866232⟩,
  ⟨86,87,7,.progression 3,4490495661,50772131⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 2,7864081985,80112347⟩,
  ⟨90,91,7,.progression 1,3701491573,35975191⟩,
  ⟨91,92,7,.progression 1,3647360203,35032247⟩,
  ⟨92,93,7,.progression 1,6760948156,61257034⟩,
  ⟨93,94,7,.progression 1,3229700623,28286338⟩,
  ⟨94,95,7,.progression 1,3111196386,26524454⟩,
  ⟨95,96,7,.progression 1,5967158085,49404367⟩,
  ⟨96,97,7,.progression 0,5634974699,44811281⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10407822994,77800890⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80189842329 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2404816573,16949183⟩,
  ⟨129,130,7,.progression 0,6730016825,45173430⟩,
  ⟨130,131,7,.progression 0,6410586076,41643504⟩,
  ⟨131,132,7,.progression 0,2023889062,12697011⟩,
  ⟨132,133,7,.progression 12,3909288788,23909543⟩,
  ⟨133,134,6,.progression 12,5600635900,33058327⟩,
  ⟨134,135,6,.progression 12,3605896055,20732226⟩,
  ⟨135,136,6,.progression 12,1735308686,9700225⟩,
  ⟨136,137,6,.progression 12,6523532941,34915271⟩,
  ⟨137,138,6,.progression 12,1537901913,7913515⟩,
  ⟨138,139,6,.progression 12,4436526242,22264401⟩,
  ⟨139,140,6,.progression 12,4249027276,20767625⟩,
  ⟨140,141,6,.progression 12,4041432529,19189416⟩,
  ⟨141,142,6,.progression 12,3866156841,17920873⟩,
  ⟨142,143,6,.progression 12,3676373386,16614313⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61094837956 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 12,4678003644,20688420⟩,
  ⟨144,145,6,.progression 12,5559638969,24072504⟩,
  ⟨145,146,6,.progression 11,3157499491,13356739⟩,
  ⟨146,147,6,.progression 11,3046545221,12600614⟩,
  ⟨147,148,6,.progression 11,2906448770,11685270⟩,
  ⟨148,149,6,.progression 11,2765874919,10812722⟩,
  ⟨149,150,6,.progression 11,4424035669,16921347⟩,
  ⟨150,151,6,.progression 11,5052807038,18861773⟩,
  ⟨151,152,6,.progression 11,3994529565,14564182⟩,
  ⟨152,153,6,.progression 11,3833443082,13746263⟩,
  ⟨153,154,6,.progression 11,2920410092,10289663⟩,
  ⟨154,155,6,.progression 11,4169041235,14465222⟩,
  ⟨155,156,6,.progression 11,2670978947,9170423⟩,
  ⟨156,157,6,.progression 11,4427760938,15028284⟩,
  ⟨157,158,6,.progression 11,3027675808,10205460⟩,
  ⟨158,159,6,.progression 11,3487281164,11701193⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60350144631 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 11,3319006985,11104622⟩,
  ⟨160,161,6,.progression 10,3692074891,12163943⟩,
  ⟨161,162,6,.progression 10,4524333885,14663662⟩,
  ⟨162,163,6,.progression 10,3830074917,12238958⟩,
  ⟨163,192,6,.progression 10,2750328989,8697143⟩,
  ⟨192,193,6,.progression 10,3493880620,10947868⟩,
  ⟨193,194,6,.progression 10,3341126060,10405796⟩,
  ⟨194,195,6,.progression 10,3619026303,11233105⟩,
  ⟨195,196,6,.progression 10,2286942470,7086054⟩,
  ⟨196,197,5,.progression 10,5076467660,15761053⟩,
  ⟨197,198,5,.progression 10,3111501422,9705975⟩,
  ⟨198,199,5,.progression 10,4296461580,13495175⟩,
  ⟨199,200,5,.progression 10,3140844770,9970942⟩,
  ⟨200,201,5,.progression 10,3009497655,9661832⟩,
  ⟨201,202,5,.progression 10,3156854940,10286951⟩,
  ⟨202,256,5,.progression 10,3018087465,9997161⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 55843930852 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3931452816,13270911⟩,
  ⟨257,258,5,.progression 10,2764054424,9512200⟩,
  ⟨258,260,5,.progression 10,3585684596,12654292⟩,
  ⟨260,261,5,.progression 10,3880515683,14046953⟩,
  ⟨261,262,5,.progression 10,2836689905,10546025⟩,
  ⟨262,264,5,.progression 10,2915189369,11163189⟩,
  ⟨264,265,5,.progression 10,4585190353,18077170⟩,
  ⟨265,266,5,.progression 10,2851646931,11625231⟩,
  ⟨266,267,5,.progression 10,3271476487,13787214⟩,
  ⟨267,269,5,.progression 10,2604031518,11368741⟩,
  ⟨269,270,5,.progression 10,3497987826,15783987⟩,
  ⟨270,271,5,.progression 10,3495799957,16399716⟩,
  ⟨271,273,5,.progression 10,3354093169,16298265⟩,
  ⟨273,274,5,.progression 10,3493962103,17676143⟩,
  ⟨274,275,5,.progression 10,3204371259,16861855⟩,
  ⟨275,277,5,.progression 10,3205376693,17531867⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 53704126848 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,5,.progression 10,3193803569,18208336⟩,
  ⟨278,279,5,.progression 10,3182765095,18896659⟩,
  ⟨279,281,5,.progression 10,3511104208,21770896⟩,
  ⟨281,282,4,.progression 10,2919768254,18853423⟩,
  ⟨282,283,4,.progression 10,3434370766,23198054⟩,
  ⟨283,284,4,.progression 10,3187783587,22478665⟩,
  ⟨284,286,4,.progression 10,3255023335,23944892⟩,
  ⟨286,287,4,.progression 10,3582287043,27605139⟩,
  ⟨287,288,4,.progression 10,3065051788,24738118⟩,
  ⟨288,290,4,.progression 10,3457744295,29156663⟩,
  ⟨290,291,4,.progression 10,2735994817,24105209⟩,
  ⟨291,320,4,.progression 9,3655619809,33607292⟩,
  ⟨320,322,4,.progression 9,3044165125,29229228⟩,
  ⟨322,323,4,.progression 9,3070490419,30709801⟩,
  ⟨323,325,3,.progression 9,3637245436,38062365⟩,
  ⟨325,326,3,.progression 9,3538984892,38854542⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 52895621720 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3325554544,34758924⟩,
  ⟨327,328,3,.geometry,3125607612,30972037⟩,
  ⟨328,330,3,.geometry,3172724413,29803608⟩,
  ⟨330,331,3,.geometry,3206851244,28497289⟩,
  ⟨331,332,3,.geometry,3125342957,26263415⟩,
  ⟨332,334,3,.geometry,3566969811,28387138⟩,
  ⟨334,335,3,.geometry,3322427322,25019575⟩,
  ⟨335,336,2,.geometry,3229371083,23029356⟩,
  ⟨336,340,2,.geometry,3133630005,21172281⟩,
  ⟨340,341,2,.geometry,3566864596,22865480⟩,
  ⟨341,345,2,.geometry,3414366678,20742012⟩,
  ⟨345,349,2,.geometry,3067500205,17638164⟩,
  ⟨349,352,2,.geometry,3322191851,18113098⟩,
  ⟨352,384,1,.geometry,3367731976,17405470⟩,
  ⟨384,389,1,.geometry,3077705247,15033205⟩,
  ⟨389,394,1,.geometry,3388876372,15716095⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 52789133063 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3434011633,15054358⟩,
  ⟨398,402,1,.geometry,3444257176,14296795⟩,
  ⟨402,407,1,.geometry,3387211797,13296495⟩,
  ⟨407,411,1,.geometry,3138587170,11678713⟩,
  ⟨411,418,1,.geometry,3360047979,11816212⟩,
  ⟨418,452,1,.geometry,3200674496,10659319⟩,
  ⟨452,458,1,.geometry,3543686633,11147626⟩,
  ⟨458,463,1,.geometry,3209144345,9536561⟩,
  ⟨463,470,1,.geometry,3289569783,9238664⟩,
  ⟨470,475,0,.geometry,3698838306,9830264⟩,
  ⟨475,482,0,.geometry,3330907726,8385007⟩,
  ⟨482,516,0,.geometry,3390586357,8077699⟩,
  ⟨516,522,0,.geometry,3308516294,7468445⟩,
  ⟨522,528,0,.geometry,3338792858,7136896⟩,
  ⟨528,533,0,.geometry,3678140312,7432549⟩,
  ⟨533,540,0,.geometry,3237220109,6187477⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 54151436054 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3319025060,6002251⟩,
  ⟨546,581,0,.geometry,3482535092,5953044⟩,
  ⟨581,589,0,.geometry,3493339474,5643188⟩,
  ⟨589,596,0,.geometry,3425990376,5226941⟩,
  ⟨596,604,0,.geometry,3568206095,5140191⟩,
  ⟨604,611,0,.geometry,3524480453,4797438⟩,
  ⟨611,647,0,.geometry,3398864600,4361826⟩,
  ⟨647,654,12,.geometry,3474873765,4213557⟩,
  ⟨654,662,12,.geometry,3424453483,3935363⟩,
  ⟨662,674,12,.geometry,3641928809,3961577⟩,
  ⟨674,716,12,.geometry,3510868428,3613757⟩,
  ⟨716,728,12,.geometry,3603373207,3508487⟩,
  ⟨728,769,12,.geometry,3545823344,3267281⟩,
  ⟨769,782,12,.geometry,3504784103,3052538⟩,
  ⟨782,795,12,.geometry,3665285373,3018153⟩,
  ⟨795,837,12,.geometry,3562977814,2773886⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 56215278954 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3589742780,2640154⟩,
  ⟨852,866,12,.geometry,3609106206,2505784⟩,
  ⟨866,910,12,.geometry,3607861604,2364557⟩,
  ⟨910,924,12,.geometry,3610223494,2232801⟩,
  ⟨924,968,12,.geometry,3745889318,2185851⟩,
  ⟨968,981,12,.geometry,3692794663,2031126⟩,
  ⟨981,1024,12,.geometry,3766674232,1952065⟩,
  ⟨1024,1037,12,.geometry,3666560870,1791158⟩,
  ⟨1037,1051,12,.geometry,3876987840,1782476⟩,
  ⟨1051,1097,12,.geometry,3742683613,1619818⟩,
  ⟨1097,1155,12,.geometry,3747124371,1526035⟩,
  ⟨1155,1182,12,.geometry,3907071127,1495176⟩,
  ⟨1182,1238,12,.geometry,3904841518,1404476⟩,
  ⟨1238,1291,12,.geometry,3968158361,1341314⟩,
  ⟨1291,1312,12,.geometry,3199642962,1020899⟩,
  ⟨1312,1345,12,.off,738255202,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 56401511851 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,12,.off,4101466015,0⟩,
  ⟨1372,1377,12,.off,4054364932,0⟩,
  ⟨1377,1410,11,.off,4072690479,0⟩,
  ⟨1410,1415,11,.off,4191179192,0⟩,
  ⟨1415,1420,11,.off,4107366808,0⟩,
  ⟨1420,1425,11,.off,4240814544,0⟩,
  ⟨1425,1429,11,.off,4167831265,0⟩,
  ⟨1429,1433,11,.off,4184685930,0⟩,
  ⟨1433,1439,11,.off,4350916594,0⟩,
  ⟨1439,1443,11,.off,4394770655,0⟩,
  ⟨1443,1476,11,.off,4370562962,0⟩,
  ⟨1476,1480,11,.off,4390935048,0⟩,
  ⟨1480,1485,11,.off,4377879572,0⟩,
  ⟨1485,1490,11,.off,4449334038,0⟩,
  ⟨1490,1495,11,.off,4576908002,0⟩,
  ⟨1495,1499,11,.off,4621977559,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 446767 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 446767 68653683595 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1499,1539,11,.off,4579667506,0⟩,
  ⟨1539,1540,11,.off,199904281,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 470096 446767 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 446767 470096 4779571787 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 147981792583 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67791950254) (y := 80189842329) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234275864935 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86294072352) (y := 147981792583) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M200_919 (atoms : Atoms) : Ideal.Paid params 200 919 121444982587 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 919)
    (x := 61094837956) (y := 60350144631) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M919_4345 (atoms : Atoms) : Ideal.Paid params 919 4345 109548057700 [] :=
  Ideal.Paid.append (o := params) (a := 919) (b := 1996) (c := 4345)
    (x := 55843930852) (y := 53704126848) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M200_4345 (atoms : Atoms) : Ideal.Paid params 200 4345 230993040287 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 919) (c := 4345)
    (x := 121444982587) (y := 109548057700) (xs := []) (ys := [])
    (by decide) (by decide) (M200_919 atoms) (M919_4345 atoms)

private theorem M29_4345 (atoms : Atoms) : Ideal.Paid params 29 4345 465268905222 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 4345)
    (x := 234275864935) (y := 230993040287) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_4345 atoms)

private theorem M9475_45110 (atoms : Atoms) : Ideal.Paid params 9475 45110 106940569117 [] :=
  Ideal.Paid.append (o := params) (a := 9475) (b := 20670) (c := 45110)
    (x := 52789133063) (y := 54151436054) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M4345_45110 (atoms : Atoms) : Ideal.Paid params 4345 45110 159836190837 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 45110)
    (x := 52895621720) (y := 106940569117) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M9475_45110 atoms)

private theorem M45110_204675 (atoms : Atoms) : Ideal.Paid params 45110 204675 112616790805 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 98458) (c := 204675)
    (x := 56215278954) (y := 56401511851) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M204675_470096 (atoms : Atoms) : Ideal.Paid params 204675 470096 73433255382 [] :=
  Ideal.Paid.append (o := params) (a := 204675) (b := 446767) (c := 470096)
    (x := 68653683595) (y := 4779571787) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M45110_470096 (atoms : Atoms) : Ideal.Paid params 45110 470096 186050046187 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 204675) (c := 470096)
    (x := 112616790805) (y := 73433255382) (xs := []) (ys := [])
    (by decide) (by decide) (M45110_204675 atoms) (M204675_470096 atoms)

private theorem M4345_470096 (atoms : Atoms) : Ideal.Paid params 4345 470096 345886237024 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 45110) (c := 470096)
    (x := 159836190837) (y := 186050046187) (xs := []) (ys := [])
    (by decide) (by decide) (M4345_45110 atoms) (M45110_470096 atoms)

private theorem M29_470096 (atoms : Atoms) : Ideal.Paid params 29 470096 811155142246 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 4345) (c := 470096)
    (x := 465268905222) (y := 345886237024) (xs := []) (ys := [])
    (by decide) (by decide) (M29_4345 atoms) (M4345_470096 atoms)

private theorem budget : ticks 188802606145 ≤ params.sharpMainLo - ticks 811155142246 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 188802606145 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 811155142246) (amount := 188802606145)
    valid logRange (M29_470096 atoms) budget

end Ideal.G485
