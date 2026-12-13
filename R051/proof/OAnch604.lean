import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G604 and Blocks.VerifiedGroups.V604. -/
namespace Ideal.G604

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨434257487147827200,451627786633740288,53,2635123⟩
def heads : Array DesignQuote := #[
  ⟨1,4,813829221868153852,271551745622875706,7705086458108844687811405⟩,
  ⟨1,5,1576684474509798587,430135114129673199,7157420999076598374216967⟩,
  ⟨2,5,2029337309227706600,486441119127592308,7025225888275711333004516⟩,
  ⟨2,6,3698059011608527641,764273835244697915,6610935853533645694919069⟩,
  ⟨2,7,5964059948772934165,1121353689725172268,6278087449552840823294863⟩,
  ⟨2,8,8927132632309263182,1564301821678019809,6031509231516770676617743⟩,
  ⟨2,9,12688060558321444638,2097965633863777733,5854324249403197704751473⟩,
  ⟨2,10,17181343828595027646,2717756089684082842,5701091966748978407583553⟩,
  ⟨2,11,22540080509523797774,3429740377928891193,5582840905784811400982604⟩,
  ⟨2,12,28743779499498976016,4232242743923866464,5483496831852822900820989⟩,
  ⟨2,13,35762656745315579280,5123811790559912476,5394953611767296353239750⟩,
  ⟨2,14,43666462155718183377,6106910255172039290,5319388222697228118451343⟩,
  ⟨3,13,59835244703385960231,7468976676694372357,5214636248945798653711449⟩,
  ⟨3,14,73737735233572222551,9005212248428324461,5120874304710183215536016⟩,
  ⟨4,14,130739905180230320330,13860504300289236501,5056818612675138679484533⟩,
  ⟨5,14,228812247487653654610,21292724112774423811,5026351459913052845962761⟩,
  ⟨6,14,395941291174030749742,32575849432752939171,5012755518810891559290106⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9692193430,200263893⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8695330438,164300200⟩,
  ⟨35,66,16,.progression 12,8409680014,154667243⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,15,.progression 11,7649133287,129839224⟩,
  ⟨70,72,15,.progression 10,7212330267,116463776⟩,
  ⟨72,75,15,.progression 10,7014282244,110645176⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,15,.progression 9,6477166887,95581735⟩,
  ⟨79,80,15,.progression 9,6163720132,87233031⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 8,5744096881,76598548⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 8,5268306520,65329398⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73527162324 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 7,10021311238,119213551⟩,
  ⟨85,86,15,.progression 7,9463851593,107274350⟩,
  ⟨86,87,15,.progression 7,4522104147,49365732⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 6,7922829196,77586823⟩,
  ⟨90,91,15,.progression 6,3729945114,34767367⟩,
  ⟨91,92,15,.progression 6,3675598471,33851965⟩,
  ⟨92,93,15,.progression 5,6815300832,58921104⟩,
  ⟨93,94,15,.progression 5,3256278668,27111666⟩,
  ⟨94,95,15,.progression 5,3137305114,25344046⟩,
  ⟨95,96,15,.progression 5,6018366474,47030272⟩,
  ⟨96,97,15,.progression 5,5684871871,42487094⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 4,10504227649,73570389⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75448514726 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 4,2428145684,15969847⟩,
  ⟨129,130,14,.progression 4,6797237376,42410155⟩,
  ⟨130,131,14,.progression 3,6474508289,38915283⟩,
  ⟨131,132,14,.progression 3,2044029285,11757519⟩,
  ⟨132,133,14,.progression 3,3948137519,22097244⟩,
  ⟨133,134,14,.progression 3,5656263330,30555087⟩,
  ⟨134,135,14,.progression 3,3642098670,19163467⟩,
  ⟨135,136,14,.progression 3,1752943406,8966766⟩,
  ⟨136,137,14,.progression 2,6591192004,32046239⟩,
  ⟨137,138,14,.progression 2,1554176072,7207184⟩,
  ⟨138,139,14,.progression 2,4484128857,20164093⟩,
  ⟨139,140,14,.progression 1,4295339671,18658773⟩,
  ⟨140,141,14,.progression 1,4086317304,17066799⟩,
  ⟨141,142,14,.progression 1,3909837110,15785814⟩,
  ⟨142,143,14,.progression 1,3718750363,14464883⟩,
  ⟨143,144,14,.progression 1,4732970419,17804412⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66449108924 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 0,5626373750,20392562⟩,
  ⟨145,146,14,.progression 0,3196319101,11083830⟩,
  ⟨146,147,14,.progression 0,3084605543,10401189⟩,
  ⟨147,148,14,.progression 0,2943551062,9574232⟩,
  ⟨148,149,14,.progression 0,2802016884,8785195⟩,
  ⟨149,150,14,.progression 0,4483004555,13646448⟩,
  ⟨150,151,14,.progression 0,5121824084,15067439⟩,
  ⟨151,152,14,.progression 0,4050571936,11509172⟩,
  ⟨152,153,14,.progression 20,3888389867,10687853⟩,
  ⟨153,154,14,.progression 20,2963373367,7834838⟩,
  ⟨154,155,13,.progression 20,4230541325,10769359⟩,
  ⟨155,156,13,.progression 20,2709779819,6698631⟩,
  ⟨156,157,13,.progression 20,4490655041,10682484⟩,
  ⟨157,158,13,.progression 20,3069852806,7088962⟩,
  ⟨158,159,13,.progression 20,3534919996,7946808⟩,
  ⟨159,160,13,.progression 20,3363211841,7331839⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59728491818 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,13,.progression 20,3739965582,7928730⟩,
  ⟨161,162,13,.progression 20,4581348857,9459735⟩,
  ⟨162,163,13,.progression 20,3876824828,7808949⟩,
  ⟨163,192,13,.progression 20,2782879004,5492581⟩,
  ⟨192,193,13,.progression 20,3533712972,6832731⟩,
  ⟨193,194,13,.progression 19,3377805711,6372300⟩,
  ⟨194,195,13,.progression 19,3657401275,6730043⟩,
  ⟨195,196,13,.progression 19,2309919700,4111752⟩,
  ⟨196,197,13,.progression 19,5128052827,8870318⟩,
  ⟨197,198,13,.progression 19,3143696853,5301080⟩,
  ⟨198,199,13,.progression 19,4341705341,7160079⟩,
  ⟨199,200,13,.progression 19,3174600668,5116539⟩,
  ⟨200,201,13,.progression 19,3042414330,4819230⟩,
  ⟨201,202,13,.progression 19,3192080400,4970354⟩,
  ⟨202,256,13,.progression 19,3052423393,4686544⟩,
  ⟨256,257,13,.progression 19,3977092231,6032853⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 57013617790 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2796757753,4204005⟩,
  ⟨258,260,13,.progression 19,3629097446,5411047⟩,
  ⟨260,261,13,.progression 19,3928533190,5828613⟩,
  ⟨261,262,13,.progression 18,2872562730,4205564⟩,
  ⟨262,264,13,.progression 18,2952915252,4242909⟩,
  ⟨264,265,13,.progression 18,4645841642,6573448⟩,
  ⟨265,266,13,.progression 18,2890297938,4030913⟩,
  ⟨266,267,13,.progression 18,3316873934,4573690⟩,
  ⟨267,269,13,.progression 18,2641061763,3608632⟩,
  ⟨269,270,13,.progression 18,3548859629,4819483⟩,
  ⟨270,271,13,.progression 18,3547981721,4796926⟩,
  ⟨271,273,12,.progression 18,3403433262,4596436⟩,
  ⟨273,274,11,.progression 18,3542978039,4793168⟩,
  ⟨274,275,11,.progression 18,3244400656,4411223⟩,
  ⟨275,277,11,.progression 18,3240456112,4437455⟩,
  ⟨277,278,11,.progression 18,3223301390,4458299⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 53500344268 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,10,.progression 18,3206572732,4488704⟩,
  ⟨279,281,10,.progression 18,3528121582,5017436⟩,
  ⟨281,282,10,.progression 18,2928854827,4234267⟩,
  ⟨282,283,10,.progression 18,3442328716,5076092⟩,
  ⟨283,284,10,.progression 18,3192658056,4806424⟩,
  ⟨284,286,10,.progression 18,3257381503,5012910⟩,
  ⟨286,287,9,.progression 18,3579064290,5656386⟩,
  ⟨287,288,9,.progression 18,3056757094,4969840⟩,
  ⟨288,290,9,.progression 18,3442237707,5757352⟩,
  ⟨290,291,9,.progression 18,2718656618,4684428⟩,
  ⟨291,320,8,.progression 18,3623866064,6447889⟩,
  ⟨320,322,8,.progression 18,3008542183,5542867⟩,
  ⟨322,323,8,.progression 18,3025560472,5765302⟩,
  ⟨323,325,8,.progression 18,3581147297,7076537⟩,
  ⟨325,326,8,.progression 18,3481331319,7156154⟩,
  ⟨326,327,8,.progression 18,3268557843,6977351⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 52430308242 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,7,.progression 18,3067607174,6807352⟩,
  ⟨328,330,7,.progression 18,3107772536,7176462⟩,
  ⟨330,331,7,.progression 18,3134583982,7547477⟩,
  ⟨331,332,7,.progression 18,3048186066,7657816⟩,
  ⟨332,334,7,.progression 18,3471174499,9091037⟩,
  ⟨334,335,7,.progression 18,3225635765,8814322⟩,
  ⟨335,336,7,.progression 18,3132501562,8937565⟩,
  ⟨336,340,7,.progression 18,3040768872,9065359⟩,
  ⟨340,341,6,.progression 18,3460250722,10774183⟩,
  ⟨341,345,6,.progression 18,3309311525,10779697⟩,
  ⟨345,349,6,.progression 18,2970252836,10131759⟩,
  ⟨349,352,6,.progression 18,3213750925,11461765⟩,
  ⟨352,384,6,.progression 18,3254798021,12139304⟩,
  ⟨384,389,6,.progression 18,2973881901,11634322⟩,
  ⟨389,394,5,.progression 17,3271350926,13363223⟩,
  ⟨394,398,5,.progression 17,3309138881,14157459⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 51150505295 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,5,.progression 17,3313169445,14825962⟩,
  ⟨402,407,5,.progression 17,3252206174,15236479⟩,
  ⟨407,411,5,.progression 17,3007894681,14723893⟩,
  ⟨411,418,5,.geometry,3213590624,15528503⟩,
  ⟨418,452,5,.geometry,3054953549,14008150⟩,
  ⟨452,458,5,.geometry,3374911348,14649868⟩,
  ⟨458,463,5,.geometry,3049358406,12532655⟩,
  ⟨463,470,5,.geometry,3118496716,12141168⟩,
  ⟨470,475,4,.geometry,3507298590,12918630⟩,
  ⟨475,482,4,.geometry,3155477956,11019317⟩,
  ⟨482,516,4,.geometry,3208850571,10615462⟩,
  ⟨516,522,4,.geometry,3128042921,9814799⟩,
  ⟨522,528,4,.geometry,3153347895,9379088⟩,
  ⟨528,533,4,.geometry,3469936166,9767626⟩,
  ⟨533,540,4,.geometry,3050442261,8131390⟩,
  ⟨540,546,4,.geometry,3123798644,7887972⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 51374956909 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3273573170,7823305⟩,
  ⟨581,589,4,.geometry,3279442546,7416101⟩,
  ⟨589,596,4,.geometry,3211829211,6869082⟩,
  ⟨596,604,3,.geometry,3334080326,6755077⟩,
  ⟨604,611,3,.geometry,3280440102,6304641⟩,
  ⟨611,647,3,.geometry,3150352773,5732173⟩,
  ⟨647,654,3,.geometry,3211317310,5537323⟩,
  ⟨654,662,3,.geometry,3164860840,5171729⟩,
  ⟨662,674,3,.geometry,3365996677,5206178⟩,
  ⟨674,716,3,.geometry,3245001878,4749083⟩,
  ⟨716,728,3,.geometry,3330634630,4610740⟩,
  ⟨728,769,3,.geometry,3277562979,4293755⟩,
  ⟨769,782,2,.geometry,3237037506,4011545⟩,
  ⟨782,795,2,.geometry,3375681995,3966357⟩,
  ⟨795,837,2,.geometry,3271834872,3645348⟩,
  ⟨837,852,2,.geometry,3286270607,3469602⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 52381479461 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,2,.geometry,3293356320,3293016⟩,
  ⟨866,910,2,.geometry,3281260007,3107419⟩,
  ⟨910,924,2,.geometry,3272065579,2934269⟩,
  ⟨924,968,1,.geometry,3381152211,2872569⟩,
  ⟨968,981,1,.geometry,3317782369,2669233⟩,
  ⟨981,1024,1,.geometry,3367908005,2565333⟩,
  ⟨1024,1037,1,.geometry,3262312457,2353875⟩,
  ⟨1037,1051,1,.geometry,3431683303,2342464⟩,
  ⟨1051,1097,1,.geometry,3295259359,2128703⟩,
  ⟨1097,1155,1,.geometry,3281126577,2005455⟩,
  ⟨1155,1182,1,.geometry,3401561247,1964901⟩,
  ⟨1182,1238,1,.geometry,3379722222,1845705⟩,
  ⟨1238,1291,1,.geometry,3413931660,1762699⟩,
  ⟨1291,1345,1,.geometry,3367188663,1642182⟩,
  ⟨1345,1372,0,.geometry,3476096488,1604517⟩,
  ⟨1372,1377,0,.geometry,3401331682,1486373⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 53660316862 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,0,.geometry,3383537442,1401371⟩,
  ⟨1410,1415,0,.geometry,3469743299,1359693⟩,
  ⟨1415,1420,0,.geometry,3388208547,1257303⟩,
  ⟨1420,1425,0,.geometry,3485195183,1223635⟩,
  ⟨1425,1429,0,.geometry,3412008598,1133458⟩,
  ⟨1429,1433,0,.geometry,3412049279,1071783⟩,
  ⟨1433,1439,0,.geometry,3532861877,1049059⟩,
  ⟨1439,1443,0,.geometry,3553195227,997222⟩,
  ⟨1443,1476,0,.geometry,3517858295,932357⟩,
  ⟨1476,1480,0,.geometry,3518110192,880618⟩,
  ⟨1480,1485,0,.geometry,3491024014,824692⟩,
  ⟨1485,1490,0,.geometry,3530974581,787698⟩,
  ⟨1490,1495,20,.geometry,3612775397,760113⟩,
  ⟨1495,1499,20,.geometry,3613686285,720102⟩,
  ⟨1499,1539,20,.geometry,3545361201,668788⟩,
  ⟨1539,1544,20,.geometry,3621840518,646972⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 56104144799 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,20,.geometry,3629457019,613429⟩,
  ⟨1549,1554,20,.geometry,3633735163,581046⟩,
  ⟨1554,1600,20,.geometry,3611960059,546023⟩,
  ⟨1600,1605,20,.geometry,3676843504,525580⟩,
  ⟨1605,1610,20,.geometry,3651792264,493430⟩,
  ⟨1610,1615,20,.geometry,3661817946,467282⟩,
  ⟨1615,1666,20,.geometry,3706707522,446746⟩,
  ⟨1666,1671,20,.geometry,3736298500,425124⟩,
  ⟨1671,1676,20,.geometry,3718664151,399246⟩,
  ⟨1676,1677,20,.geometry,319745311,33236⟩,
  ⟨1677,1729,20,.off,3467053481,0⟩,
  ⟨1729,1734,20,.off,3785559363,0⟩,
  ⟨1734,1739,20,.off,3822075345,0⟩,
  ⟨1739,1795,20,.off,3835873154,0⟩,
  ⟨1795,1800,20,.off,3857377277,0⟩,
  ⟨1800,1856,20,.off,3894532510,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 56014023711 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3900238755,0⟩,
  ⟨1861,1920,20,.off,3995464252,0⟩,
  ⟨1920,1925,20,.off,4048633872,0⟩,
  ⟨1925,1985,20,.off,4011170820,0⟩,
  ⟨1985,1991,20,.off,4106411896,0⟩,
  ⟨1991,2051,20,.off,4122656042,0⟩,
  ⟨2051,2058,20,.off,4205807792,0⟩,
  ⟨2058,2122,20,.off,4275301464,0⟩,
  ⟨2122,2180,19,.off,4227678355,0⟩,
  ⟨2180,2184,19,.off,4311363254,0⟩,
  ⟨2184,2244,19,.off,4326882899,0⟩,
  ⟨2244,2306,19,.off,4351221885,0⟩,
  ⟨2306,2369,19,.off,4432756891,0⟩,
  ⟨2369,2433,19,.off,4429213544,0⟩,
  ⟨2433,2497,19,.off,4465613605,0⟩,
  ⟨2497,2561,19,.off,4504371067,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 67714786393 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4535817668,0⟩,
  ⟨2625,2689,19,.off,4606042525,0⟩,
  ⟨2689,2754,19,.off,4658368244,0⟩,
  ⟨2754,3527,19,.off,1750319800,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 2635123 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 2635123 15550548237 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141897623650 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75448514726) (y := 66449108924) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 215424785974 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73527162324) (y := 141897623650) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 116742109608 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59728491818) (y := 57013617790) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 105930652510 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 53500344268) (y := 52430308242) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 222672762118 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 116742109608) (y := 105930652510) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 438097548092 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 215424785974) (y := 222672762118) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 102525462204 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 51150505295) (y := 51374956909) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 106041796323 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 52381479461) (y := 53660316862) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 208567258527 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 102525462204) (y := 106041796323) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 112118168510 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 56104144799) (y := 56014023711) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_2635123 (atoms : Atoms) : Ideal.Paid params 1023986 2635123 83265334630 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 2635123)
    (x := 67714786393) (y := 15550548237) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_2635123 (atoms : Atoms) : Ideal.Paid params 225653 2635123 195383503140 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 2635123)
    (x := 112118168510) (y := 83265334630) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_2635123 atoms)

private theorem M9948_2635123 (atoms : Atoms) : Ideal.Paid params 9948 2635123 403950761667 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 2635123)
    (x := 208567258527) (y := 195383503140) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_2635123 atoms)

private theorem M53_2635123 (atoms : Atoms) : Ideal.Paid params 53 2635123 842048309759 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 2635123)
    (x := 438097548092) (y := 403950761667) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_2635123 atoms)

private theorem budget : ticks 157182406303 ≤ params.sharpMainLo - ticks 842048309759 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 157182406303 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 842048309759) (amount := 157182406303)
    valid logRange (M53_2635123 atoms) budget

end Ideal.G604
