import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G654 and Blocks.VerifiedGroups.V654. -/
namespace Ideal.G654

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2421135159674378649,2479242403506563736,59,5632742⟩
def heads : Array DesignQuote := #[
  ⟨1,4,351423304395255998,117260004440888602,7856166569704806712954064⟩,
  ⟨1,5,680835309045470087,185738615958205436,7297762573328729765219584⟩,
  ⟨2,5,876297399480140001,210052370159859503,7162975401789676708869882⟩,
  ⟨2,6,1596875730364660438,330024589270394642,6740562033841394362631083⟩,
  ⟨2,7,2575367928079860903,484216878574555244,6401187191216278631464869⟩,
  ⟨2,8,3854865850269072047,675488342511330406,6149774106640999472786610⟩,
  ⟨2,9,5478889276044477680,905932160293851594,5969114909537577130677820⟩,
  ⟨2,10,7419154390902736162,1173566718986178476,5812878072620486456687309⟩,
  ⟨2,11,9733134876347908014,1481011919199968269,5692308363632843256196386⟩,
  ⟨2,12,12411982372200812391,1827544145625351413,5591016366876413646630433⟩,
  ⟨2,13,15442835686289723141,2212536663821465695,5500737005393341964937419⟩,
  ⟨2,14,18855813842132746371,2637052919689487804,5423689942175220072367433⟩,
  ⟨3,13,25837729767043584099,3225213066736759971,5316884008358539424729769⟩,
  ⟨3,14,31841027489404531047,3888581993165783196,5221283594811049713345171⟩,
  ⟨3,15,38592080302875382388,4619119790737941577,5140336443695853599532981⟩,
  ⟨4,15,69221979666133707075,7204254059593864890,5068122548629981999707226⟩,
  ⟨5,15,122981745367094649287,11246392312256678093,5032922796956186914878484⟩,
  ⟨6,15,217044405605710646370,17553514990520369856,5016754315417308413394314⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8678314953,157808052⟩,
  ⟨35,66,17,.progression 14,8392382583,148187337⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7631863280,124038121⟩,
  ⟨70,72,17,.progression 14,7195872104,111196431⟩,
  ⟨72,75,17,.progression 14,6998191204,105650932⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6462070902,91330823⟩,
  ⟨79,80,17,.progression 13,6149203571,83384733⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5730354276,73321888⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 11,5255439390,62530268⟩,
  ⟨84,85,17,.progression 11,9996522415,114009874⟩,
  ⟨85,86,17,.progression 10,9440083798,102513635⟩,
  ⟨86,87,17,.progression 10,4510603588,47131718⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87662005876 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7901868011,73815200⟩,
  ⟨90,91,16,.progression 8,3719288192,32996862⟩,
  ⟨91,92,16,.progression 8,3664854489,32105096⟩,
  ⟨92,93,16,.progression 8,6792956597,55878456⟩,
  ⟨93,94,16,.progression 7,3244861501,25673760⟩,
  ⟨94,95,16,.progression 7,3125693531,23967673⟩,
  ⟨95,96,16,.progression 7,5994721165,44404418⟩,
  ⟨96,97,16,.progression 7,5660673111,40018201⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10454367656,69198775⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2415340301,14993041⟩,
  ⟨129,130,16,.progression 5,6758847674,39574242⟩,
  ⟨130,131,16,.progression 5,6437605594,36208891⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66659912437 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2032253592,10939700⟩,
  ⟨132,133,16,.progression 5,3925228991,20560003⟩,
  ⟨133,134,16,.progression 4,5623121184,28425000⟩,
  ⟨134,135,16,.progression 4,3620594071,17778076⟩,
  ⟨135,136,16,.progression 4,1742502968,8291600⟩,
  ⟨136,137,16,.progression 4,6551353088,29678153⟩,
  ⟨137,138,16,.progression 4,1544643500,6687102⟩,
  ⟨138,139,16,.progression 4,4456343480,18734287⟩,
  ⟨139,140,16,.progression 3,4268412598,17340983⟩,
  ⟨140,141,16,.progression 3,4060338807,15839436⟩,
  ⟨141,142,16,.progression 3,3884657843,14631026⟩,
  ⟨142,143,16,.progression 3,3694434705,13384722⟩,
  ⟨143,144,16,.progression 3,4701565694,16447660⟩,
  ⟨144,145,15,.progression 2,5587593442,18758062⟩,
  ⟨145,146,15,.progression 2,3172537020,10182740⟩,
  ⟨146,147,15,.progression 2,3060499788,9547197⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62183306518 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2919033129,8772543⟩,
  ⟨148,149,15,.progression 1,2777080443,8023044⟩,
  ⟨149,150,15,.progression 1,4440884356,12425820⟩,
  ⟨150,151,15,.progression 1,5070499849,13667511⟩,
  ⟨151,152,15,.progression 1,4007134114,10394059⟩,
  ⟨152,153,15,.progression 1,3844447657,9687193⟩,
  ⟨153,154,15,.progression 0,2927755425,7097287⟩,
  ⟨154,155,15,.progression 0,4177942858,9735405⟩,
  ⟨155,156,15,.progression 0,2675825221,6044651⟩,
  ⟨156,157,15,.progression 0,4433757937,9614185⟩,
  ⟨157,158,15,.progression 0,3030592500,6365401⟩,
  ⟨158,159,15,.progression 0,3489297954,7119266⟩,
  ⟨159,160,15,.progression 0,3319306012,6548858⟩,
  ⟨160,161,15,.progression 21,3690576080,7037426⟩,
  ⟨161,162,15,.progression 21,4520111432,8290914⟩,
  ⟨162,163,15,.progression 21,3824335746,6750580⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59286154856 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2744750600,4686538⟩,
  ⟨192,193,15,.progression 21,3484627064,5740764⟩,
  ⟨193,194,15,.progression 21,3330261747,5314412⟩,
  ⟨194,195,15,.progression 21,3605322395,5604988⟩,
  ⟨195,196,15,.progression 21,2276464796,3417234⟩,
  ⟨196,197,15,.progression 21,5052563458,7356760⟩,
  ⟨197,198,14,.progression 21,3094609723,4387283⟩,
  ⟨198,199,14,.progression 21,4269774178,5913340⟩,
  ⟨199,200,14,.progression 21,3118405616,4214988⟩,
  ⟨200,201,14,.progression 21,2985518668,3961253⟩,
  ⟨201,202,14,.progression 20,3128664839,4062303⟩,
  ⟨202,256,14,.progression 20,2988246611,3767041⟩,
  ⟨256,257,14,.progression 20,3888553588,4763778⟩,
  ⟨257,258,14,.progression 20,2731157068,3263488⟩,
  ⟨258,260,14,.progression 20,3538588715,4113235⟩,
  ⟨260,261,14,.progression 20,3824886166,4342359⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54137304996 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2792526269,3104003⟩,
  ⟨262,264,14,.progression 20,2865877163,3122891⟩,
  ⟨264,265,14,.progression 20,4501593714,4825225⟩,
  ⟨265,266,14,.progression 20,2795352693,2949878⟩,
  ⟨266,267,14,.progression 20,3201976040,3337111⟩,
  ⟨267,269,14,.progression 20,2544515201,2624739⟩,
  ⟨269,270,14,.progression 20,3412710105,3495340⟩,
  ⟨270,271,14,.progression 20,3404200212,3467330⟩,
  ⟨271,273,14,.progression 19,3260570508,3299932⟩,
  ⟨273,274,14,.progression 19,3389668558,3365220⟩,
  ⟨274,275,14,.progression 19,3102415813,3030716⟩,
  ⟨275,277,14,.progression 19,3097033406,2985129⟩,
  ⟨277,278,14,.progression 19,3078864582,2932820⟩,
  ⟨278,279,14,.progression 19,3061207541,2889837⟩,
  ⟨279,281,14,.progression 19,3368458919,3157847⟩,
  ⟨281,282,14,.progression 19,2796529872,2611268⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50724699882 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3287090443,3063841⟩,
  ⟨283,284,14,.progression 19,3048938697,2843798⟩,
  ⟨284,286,14,.progression 19,3111016218,2910086⟩,
  ⟨286,287,13,.progression 19,3420218154,3218144⟩,
  ⟨287,288,13,.progression 19,2921568041,2773553⟩,
  ⟨288,290,13,.progression 19,3290526399,3157379⟩,
  ⟨290,291,13,.progression 19,2599267691,2526319⟩,
  ⟨291,320,13,.progression 19,3466665048,3421140⟩,
  ⟨320,322,13,.progression 19,2881220029,2894567⟩,
  ⟨322,323,12,.progression 19,2898227273,2968697⟩,
  ⟨323,325,11,.progression 19,3430426264,3593668⟩,
  ⟨325,326,11,.progression 19,3332329903,3584523⟩,
  ⟨326,327,11,.progression 19,3126386048,3453292⟩,
  ⟨327,328,11,.progression 19,2933573714,3331905⟩,
  ⟨328,330,10,.progression 19,2971902633,3476487⟩,
  ⟨330,331,10,.progression 19,2996175582,3620146⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49766369682 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2912200642,3639489⟩,
  ⟨332,334,10,.progression 19,3314714353,4285279⟩,
  ⟨334,335,10,.progression 19,3078670799,4123125⟩,
  ⟨335,336,9,.progression 19,2987602903,4151127⟩,
  ⟨336,340,9,.progression 19,2896114589,4182783⟩,
  ⟨340,341,9,.progression 19,3293149043,4942128⟩,
  ⟨341,345,9,.progression 19,3148928188,4917606⟩,
  ⟨345,349,9,.progression 19,2825755715,4598495⟩,
  ⟨349,352,8,.progression 19,3054677612,5178827⟩,
  ⟨352,384,8,.progression 19,3090311828,5462433⟩,
  ⟨384,389,8,.progression 19,2820154071,5214320⟩,
  ⟨389,394,8,.progression 19,3101056322,5976944⟩,
  ⟨394,398,8,.progression 19,3137534356,6326811⟩,
  ⟨398,402,8,.progression 19,3142018152,6620541⟩,
  ⟨402,407,7,.progression 19,3082058012,6799010⟩,
  ⟨407,411,7,.progression 19,2848245215,6566143⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48816176861 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3040351528,7342141⟩,
  ⟨418,452,7,.progression 19,2887727344,7291951⟩,
  ⟨452,458,7,.progression 19,3187126682,8431785⟩,
  ⟨458,463,7,.progression 19,2876842141,7971573⟩,
  ⟨463,470,7,.progression 18,2939080192,8510119⟩,
  ⟨470,475,7,.progression 18,3302916574,9999017⟩,
  ⟨475,482,6,.progression 18,2970701665,9408777⟩,
  ⟨482,516,6,.progression 18,3019448786,10013378⟩,
  ⟨516,522,6,.progression 18,2941924177,10204605⟩,
  ⟨522,528,6,.geometry,2964150932,9963575⟩,
  ⟨528,533,6,.geometry,3259892974,10376325⟩,
  ⟨533,540,6,.geometry,2864120806,8638122⟩,
  ⟨540,546,5,.geometry,2927388989,8379534⟩,
  ⟨546,581,5,.geometry,3061236077,8310838⟩,
  ⟨581,589,5,.geometry,3059956042,7878257⟩,
  ⟨589,596,5,.geometry,2989947840,7297149⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 48432829895 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3102193025,7176040⟩,
  ⟨604,611,5,.geometry,3052268482,6697534⟩,
  ⟨611,647,5,.geometry,2931211697,6089391⟩,
  ⟨647,654,5,.geometry,2987914836,5882398⟩,
  ⟨654,662,5,.geometry,2944666848,5494021⟩,
  ⟨662,674,5,.geometry,3131779810,5530617⟩,
  ⟨674,716,4,.geometry,3016405922,5045036⟩,
  ⟨716,728,4,.geometry,3089967212,4898072⟩,
  ⟨728,769,4,.geometry,3034637123,4561333⟩,
  ⟨769,782,4,.geometry,2993262668,4261537⟩,
  ⟨782,795,4,.geometry,3123606810,4213532⟩,
  ⟨795,837,4,.geometry,3029661871,3872519⟩,
  ⟨837,852,4,.geometry,3045293338,3685821⟩,
  ⟨852,866,4,.geometry,3054236232,3498230⟩,
  ⟨866,910,4,.geometry,3045468021,3301067⟩,
  ⟨910,924,4,.geometry,3039471470,3117127⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 48699369640 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3144322665,3051582⟩,
  ⟨968,981,3,.geometry,3083449659,2835574⟩,
  ⟨981,1024,3,.geometry,3127980523,2725199⟩,
  ⟨1024,1037,3,.geometry,3027863148,2500563⟩,
  ⟨1037,1051,3,.geometry,3182778871,2488441⟩,
  ⟨1051,1097,3,.geometry,3053992953,2261359⟩,
  ⟨1097,1155,3,.geometry,3038559746,2130431⟩,
  ⟨1155,1182,3,.geometry,3147535433,2087350⟩,
  ⟨1182,1238,3,.geometry,3124718655,1960726⟩,
  ⟨1238,1291,3,.geometry,3153629093,1872547⟩,
  ⟨1291,1345,2,.geometry,3102191732,1744519⟩,
  ⟨1345,1372,2,.geometry,3197547955,1704507⟩,
  ⟨1372,1377,2,.geometry,3127102276,1579001⟩,
  ⟨1377,1410,2,.geometry,3109050059,1488702⟩,
  ⟨1410,1415,2,.geometry,3186403657,1444427⟩,
  ⟨1415,1420,2,.geometry,3109672928,1335656⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49950009937 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3196679213,1299889⟩,
  ⟨1425,1429,1,.geometry,3125290393,1204092⟩,
  ⟨1429,1433,1,.geometry,3120398505,1138574⟩,
  ⟨1433,1439,1,.geometry,3225590345,1114434⟩,
  ⟨1439,1443,1,.geometry,3238644348,1059367⟩,
  ⟨1443,1476,1,.geometry,3200727436,990459⟩,
  ⟨1476,1480,1,.geometry,3195088164,935496⟩,
  ⟨1480,1485,1,.geometry,3164422118,876085⟩,
  ⟨1485,1490,1,.geometry,3194395640,836785⟩,
  ⟨1490,1495,1,.geometry,3262679204,807481⟩,
  ⟨1495,1499,1,.geometry,3270951831,764977⟩,
  ⟨1499,1539,0,.geometry,3216396776,710465⟩,
  ⟨1539,1544,0,.geometry,3282812667,687290⟩,
  ⟨1544,1549,0,.geometry,3286590224,651656⟩,
  ⟨1549,1554,0,.geometry,3287221385,617254⟩,
  ⟨1554,1600,0,.geometry,3264144825,580049⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 51546307427 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3319240177,558333⟩,
  ⟨1605,1610,0,.geometry,3292975338,524178⟩,
  ⟨1610,1615,0,.geometry,3298180407,496401⟩,
  ⟨1615,1666,0,.geometry,3334615627,474586⟩,
  ⟨1666,1671,0,.geometry,3357057287,451616⟩,
  ⟨1671,1676,0,.geometry,3336897071,424125⟩,
  ⟨1676,1729,0,.geometry,3393761873,407504⟩,
  ⟨1729,1734,0,.geometry,3387712051,384099⟩,
  ⟨1734,1739,0,.geometry,3415493390,365486⟩,
  ⟨1739,1795,0,.geometry,3422766574,345606⟩,
  ⟨1795,1800,21,.geometry,3430646667,327267⟩,
  ⟨1800,1856,21,.geometry,3442847278,310953⟩,
  ⟨1856,1861,21,.geometry,3426606212,293069⟩,
  ⟨1861,1920,21,.geometry,3487785332,282340⟩,
  ⟨1920,1925,21,.geometry,3510706545,268837⟩,
  ⟨1925,1985,21,.geometry,3454557359,250280⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 54318013868 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3511696640,240590⟩,
  ⟨1991,2049,21,.geometry,2506518188,163539⟩,
  ⟨2049,2051,21,.off,992720817,0⟩,
  ⟨2051,2058,21,.off,3543888083,0⟩,
  ⟨2058,2122,21,.off,3574727657,0⟩,
  ⟨2122,2180,21,.off,3526666444,0⟩,
  ⟨2180,2184,21,.off,3593474968,0⟩,
  ⟨2184,2244,21,.off,3603297175,0⟩,
  ⟨2244,2306,21,.off,3620330297,0⟩,
  ⟨2306,2369,21,.off,3684772228,0⟩,
  ⟨2369,2433,21,.off,3678313314,0⟩,
  ⟨2433,2497,21,.off,3704904717,0⟩,
  ⟨2497,2561,21,.off,3733280973,0⟩,
  ⟨2561,2625,21,.off,3755432574,0⟩,
  ⟨2625,2689,21,.off,3809475784,0⟩,
  ⟨2689,2754,21,.off,3848498000,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 54688401988 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3886793738,0⟩,
  ⟨2819,2884,21,.off,3931495017,0⟩,
  ⟨2884,3009,21,.off,3944553250,0⟩,
  ⟨3009,3076,21,.off,4009498918,0⟩,
  ⟨3076,3203,21,.off,4083275496,0⟩,
  ⟨3203,3328,20,.off,4113376575,0⟩,
  ⟨3328,3396,20,.off,4119423399,0⟩,
  ⟨3396,3530,20,.off,4172518654,0⟩,
  ⟨3530,3531,20,.off,4177603132,0⟩,
  ⟨3531,3532,20,.off,4241686693,0⟩,
  ⟨3532,3534,20,.off,4242369056,0⟩,
  ⟨3534,3535,20,.off,4305683842,0⟩,
  ⟨3535,3536,20,.off,4331513642,0⟩,
  ⟨3536,3538,20,.off,4392312760,0⟩,
  ⟨3538,3539,20,.off,4424872052,0⟩,
  ⟨3539,3540,20,.off,4196100936,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5632742 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5632742 66573077160 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 128843218955 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66659912437) (y := 62183306518) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216505224831 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87662005876) (y := 128843218955) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113423459852 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59286154856) (y := 54137304996) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 100491069564 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 50724699882) (y := 49766369682) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 213914529416 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113423459852) (y := 100491069564) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 430419754247 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216505224831) (y := 213914529416) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 97249006756 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 48816176861) (y := 48432829895) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 98649379577 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 48699369640) (y := 49950009937) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 195898386333 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 97249006756) (y := 98649379577) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1244660 (atoms : Atoms) : Ideal.Paid params 261220 1244660 105864321295 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1244660)
    (x := 51546307427) (y := 54318013868) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1244660_5632742 (atoms : Atoms) : Ideal.Paid params 1244660 5632742 121261479148 [] :=
  Ideal.Paid.append (o := params) (a := 1244660) (b := 2587549) (c := 5632742)
    (x := 54688401988) (y := 66573077160) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_5632742 (atoms : Atoms) : Ideal.Paid params 261220 5632742 227125800443 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1244660) (c := 5632742)
    (x := 105864321295) (y := 121261479148) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1244660 atoms) (M1244660_5632742 atoms)

private theorem M11515_5632742 (atoms : Atoms) : Ideal.Paid params 11515 5632742 423024186776 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 5632742)
    (x := 195898386333) (y := 227125800443) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_5632742 atoms)

private theorem M59_5632742 (atoms : Atoms) : Ideal.Paid params 59 5632742 853443941023 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 5632742)
    (x := 430419754247) (y := 423024186776) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_5632742 atoms)

private theorem budget : ticks 145839683853 ≤ params.sharpMainLo - ticks 853443941023 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 145839683853 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 853443941023) (amount := 145839683853)
    valid logRange (M59_5632742 atoms) budget

end Ideal.G654
