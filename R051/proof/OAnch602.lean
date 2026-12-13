import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G602 and Blocks.VerifiedGroups.V602. -/
namespace Ideal.G602

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨401495457792000000,417555276103680000,53,2635123⟩
def heads : Array DesignQuote := #[
  ⟨1,4,846382393735569568,282413815156369500,7705086459131899821104023⟩,
  ⟨1,5,1639751858933705429,447340518233251951,7157421000026936353427511⟩,
  ⟨2,5,2110510807488623659,505898763370661899,7025225889208496895712491⟩,
  ⟨2,6,3845981382580568909,794844787834289945,6610935854411423238052027⟩,
  ⟨2,7,6202622364200935750,1166207836110775823,6278087450386423889162423⟩,
  ⟨2,8,9284217965010272894,1626873892866378541,6031509232317613926638790⟩,
  ⟨2,9,13195583021580465379,2181884256966854695,5854324250180514936410599⟩,
  ⟨2,10,17868597640348817036,2826466330354831375,5701091967505949978722470⟩,
  ⟨2,11,23441683811016060989,3566929989365351757,5582840906526081999057245⟩,
  ⟨2,12,29893530788526236676,4401532449138904434,5483496832580902931164704⟩,
  ⟨2,13,37193163158165481213,5328764256683586976,5394953612483619916434232⟩,
  ⟨2,14,45413120825674793198,6351186658825166911,5319388223403518366691127⟩,
  ⟨3,13,62228654691758981935,7767735735746664240,5214636249638180291703758⟩,
  ⟨3,14,76687244903807722496,9365420728701332230,5120874305390115461963511⟩,
  ⟨4,14,135969501770488977375,14414924457426126127,5056818613346565829322996⟩,
  ⟨5,14,237964737945592419963,22144433054434684289,5026351460580434671040816⟩,
  ⟨6,14,411778943626103641641,33878883375103626683,5012755519476468161621845⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9694284590,200842121⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8697436379,164886382⟩,
  ⟨35,66,16,.progression 12,8411790659,155150203⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,15,.progression 11,7650401310,130217778⟩,
  ⟨70,72,15,.progression 10,7213603395,116780312⟩,
  ⟨72,75,15,.progression 10,7015557910,110962890⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,15,.progression 9,6478449576,95843714⟩,
  ⟨79,80,15,.progression 9,6165007210,87496720⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 8,5745390236,76811192⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 8,5269607471,65544447⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73546064495 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 7,10023921996,119551150⟩,
  ⟨85,86,15,.progression 7,9466472338,107614465⟩,
  ⟨86,87,15,.progression 7,4523418501,49536790⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 6,7925481205,77850836⟩,
  ⟨90,91,15,.progression 6,3731276353,34900395⟩,
  ⟨91,92,15,.progression 5,3676931064,33971984⟩,
  ⟨92,93,15,.progression 5,6817979177,59117515⟩,
  ⟨93,94,15,.progression 5,3257621826,27210450⟩,
  ⟨94,95,15,.progression 5,3138651559,25443305⟩,
  ⟨95,96,15,.progression 5,6021066731,47229859⟩,
  ⟨96,97,15,.progression 4,5687582058,42649032⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 4,10509675998,73854549⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75479009136 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 4,2429514673,16041605⟩,
  ⟨129,130,14,.progression 4,6799704142,42627325⟩,
  ⟨130,131,14,.progression 3,6476983329,39059801⟩,
  ⟨131,132,14,.progression 3,2044857378,11806029⟩,
  ⟨132,133,14,.progression 3,3949797695,22194698⟩,
  ⟨133,134,14,.progression 3,5658761437,30702126⟩,
  ⟨134,135,14,.progression 3,3643768036,19261925⟩,
  ⟨135,136,14,.progression 2,1753780258,8999390⟩,
  ⟨136,137,14,.progression 2,6594553467,32167965⟩,
  ⟨137,138,14,.progression 2,1555019755,7237847⟩,
  ⟨138,139,14,.progression 1,4486666580,20246305⟩,
  ⟨139,140,14,.progression 1,4297884750,18738365⟩,
  ⟨140,141,14,.progression 1,4088870900,17146917⟩,
  ⟨141,142,14,.progression 1,3912398260,15866397⟩,
  ⟨142,143,14,.progression 1,3721320075,14545994⟩,
  ⟨143,144,14,.progression 1,4736407317,17913215⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66484843956 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 0,5630684195,20475351⟩,
  ⟨145,146,14,.progression 0,3198914707,11133868⟩,
  ⟨146,147,14,.progression 0,3087207280,10451465⟩,
  ⟨147,148,14,.progression 0,2946160830,9624822⟩,
  ⟨148,149,14,.progression 0,2804635118,8836114⟩,
  ⟨149,150,14,.progression 0,4487380001,13731771⟩,
  ⟨150,151,14,.progression 0,5127091512,15170486⟩,
  ⟨151,152,14,.progression 20,4054976480,11561496⟩,
  ⟨152,153,14,.progression 20,3892806172,10736259⟩,
  ⟨153,154,13,.progression 20,2966392036,7873821⟩,
  ⟨154,155,13,.progression 20,4233737494,10828225⟩,
  ⟨155,156,13,.progression 20,2711916520,6738085⟩,
  ⟨156,157,13,.progression 20,4494408380,10752030⟩,
  ⟨157,158,13,.progression 20,3072541904,7138927⟩,
  ⟨158,159,13,.progression 20,3538156103,8007092⟩,
  ⟨159,160,13,.progression 20,3366459040,7392517⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59783920101 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,13,.progression 20,3743766470,7999963⟩,
  ⟨161,162,13,.progression 20,4586251924,9551897⟩,
  ⟨162,163,13,.progression 20,3881197780,7891392⟩,
  ⟨163,192,13,.progression 20,2786168540,5554762⟩,
  ⟨192,193,13,.progression 20,3538113618,6916158⟩,
  ⟨193,194,13,.progression 19,3382219876,6419649⟩,
  ⟨194,195,13,.progression 19,3662380115,6783585⟩,
  ⟨195,196,13,.progression 19,2313251115,4147706⟩,
  ⟨196,197,13,.progression 19,5135852361,8954772⟩,
  ⟨197,198,13,.progression 19,3148726955,5355716⟩,
  ⟨198,199,13,.progression 19,4348993087,7239467⟩,
  ⟨199,200,13,.progression 19,3180225828,5178016⟩,
  ⟨200,201,13,.progression 19,3048055644,4881052⟩,
  ⟨201,202,13,.progression 19,3198305636,5038780⟩,
  ⟨202,256,13,.progression 19,3058667408,4755370⟩,
  ⟨256,257,13,.progression 19,3985632922,6127264⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 57100604828 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2803038619,4273618⟩,
  ⟨258,260,13,.progression 19,3637690903,5506585⟩,
  ⟨260,261,13,.progression 18,3938302548,5937523⟩,
  ⟨261,262,13,.progression 18,2880055971,4258728⟩,
  ⟨262,264,13,.progression 18,2961010204,4300522⟩,
  ⟨264,265,13,.progression 18,4659179300,6668651⟩,
  ⟨265,266,13,.progression 18,2899024113,4093396⟩,
  ⟨266,267,13,.progression 18,3327376953,4649120⟩,
  ⟨267,269,13,.progression 18,2649841239,3671873⟩,
  ⟨269,270,13,.progression 18,3561185078,4908507⟩,
  ⟨270,271,12,.progression 18,3559486831,4890773⟩,
  ⟨271,273,12,.progression 18,3414090404,4690797⟩,
  ⟨273,274,11,.progression 18,3552009161,4896737⟩,
  ⟨274,275,11,.progression 18,3253082986,4511054⟩,
  ⟨275,277,11,.progression 18,3249543659,4542208⟩,
  ⟨277,278,11,.progression 18,3232798134,4568058⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 53654084253 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,10,.progression 18,3214794222,4603498⟩,
  ⟨279,281,10,.progression 18,3537639381,5150678⟩,
  ⟨281,282,10,.progression 18,2937128383,4350364⟩,
  ⟨282,283,10,.progression 18,3452544355,5219801⟩,
  ⟨283,284,10,.progression 18,3202584592,4946396⟩,
  ⟨284,286,9,.progression 18,3266411974,5162699⟩,
  ⟨286,287,9,.progression 18,3589056526,5829858⟩,
  ⟨287,288,9,.progression 18,3065726528,5125931⟩,
  ⟨288,290,9,.progression 18,3452822215,5941965⟩,
  ⟨290,291,8,.progression 18,2726935085,4837540⟩,
  ⟨291,320,8,.progression 18,3633652350,6662467⟩,
  ⟨320,322,8,.progression 18,3017079462,5730483⟩,
  ⟨322,323,8,.progression 18,3034551584,5963307⟩,
  ⟨323,325,8,.progression 18,3592314097,7322993⟩,
  ⟨325,326,8,.progression 18,3492750496,7408756⟩,
  ⟨326,327,7,.progression 18,3278744706,7226478⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 52586219170 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,7,.progression 18,3076229164,7052943⟩,
  ⟨328,330,7,.progression 18,3116929788,7437825⟩,
  ⟨330,331,7,.progression 18,3144280631,7824807⟩,
  ⟨331,332,7,.progression 18,3058084070,7941486⟩,
  ⟨332,334,7,.progression 18,3482985706,9430205⟩,
  ⟨334,335,7,.progression 18,3237139917,9145325⟩,
  ⟨335,336,7,.progression 18,3144213553,9275213⟩,
  ⟨336,340,6,.progression 18,3051596740,9409720⟩,
  ⟨340,341,6,.progression 18,3471031455,11185438⟩,
  ⟨341,345,6,.progression 18,3320125812,11193002⟩,
  ⟨345,349,6,.progression 18,2980439776,10521824⟩,
  ⟨349,352,6,.progression 18,3225295736,11904620⟩,
  ⟨352,384,6,.progression 18,3267043298,12609870⟩,
  ⟨384,389,5,.progression 18,2984151457,12086735⟩,
  ⟨389,394,5,.progression 17,3281220814,13870654⟩,
  ⟨394,398,5,.progression 17,3319628833,14697800⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 51325984217 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,5,.progression 17,3324183690,15394350⟩,
  ⟨402,407,5,.progression 17,3263551065,15823012⟩,
  ⟨407,411,5,.progression 17,3018877738,15292712⟩,
  ⟨411,418,5,.geometry,3225898424,15498539⟩,
  ⟨418,452,5,.geometry,3067198638,13981120⟩,
  ⟨452,458,5,.geometry,3389091886,14621600⟩,
  ⟨458,463,5,.geometry,3062781184,12508472⟩,
  ⟨463,470,5,.geometry,3132864316,12117740⟩,
  ⟨470,475,4,.geometry,3519143262,12893702⟩,
  ⟨475,482,4,.geometry,3166652200,10998054⟩,
  ⟨482,516,4,.geometry,3220769246,10594979⟩,
  ⟨516,522,4,.geometry,3140211300,9795861⟩,
  ⟨522,528,4,.geometry,3166195763,9360990⟩,
  ⟨528,533,4,.geometry,3484757263,9748778⟩,
  ⟨533,540,4,.geometry,3064087785,8115700⟩,
  ⟨540,546,4,.geometry,3138421785,7872751⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 51579303905 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3289613635,7808209⟩,
  ⟨581,589,4,.geometry,3296256301,7401791⟩,
  ⟨589,596,3,.geometry,3224825911,6855827⟩,
  ⟨596,604,3,.geometry,3346474638,6742042⟩,
  ⟨604,611,3,.geometry,3293210699,6292476⟩,
  ⟨611,647,3,.geometry,3163211841,5721113⟩,
  ⟨647,654,3,.geometry,3225043015,5526638⟩,
  ⟨654,662,3,.geometry,3179018610,5161749⟩,
  ⟨662,674,3,.geometry,3381764941,5196132⟩,
  ⟨674,716,3,.geometry,3260916666,4739919⟩,
  ⟨716,728,3,.geometry,3347731235,4601843⟩,
  ⟨728,769,2,.geometry,3294699348,4285469⟩,
  ⟨769,782,2,.geometry,3248139771,4003804⟩,
  ⟨782,795,2,.geometry,3387820476,3958703⟩,
  ⟨795,837,2,.geometry,3284163236,3638314⟩,
  ⟨837,852,2,.geometry,3299248144,3462907⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 52607535403 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,2,.geometry,3306987093,3286662⟩,
  ⟨866,910,2,.geometry,3295486134,3101423⟩,
  ⟨910,924,1,.geometry,3285879702,2928608⟩,
  ⟨924,968,1,.geometry,3394914475,2867026⟩,
  ⟨968,981,1,.geometry,3331933679,2664083⟩,
  ⟨981,1024,1,.geometry,3382956565,2560383⟩,
  ⟨1024,1037,1,.geometry,3277568273,2349332⟩,
  ⟨1037,1051,1,.geometry,3448488401,2337944⟩,
  ⟨1051,1097,1,.geometry,3312143821,2124595⟩,
  ⟨1097,1155,1,.geometry,3298710797,2001586⟩,
  ⟨1155,1182,1,.geometry,3420634653,1961110⟩,
  ⟨1182,1238,1,.geometry,3399533178,1842144⟩,
  ⟨1238,1291,1,.geometry,3434837803,1759298⟩,
  ⟨1291,1345,0,.geometry,3383752934,1639013⟩,
  ⟨1345,1372,0,.geometry,3490177044,1601421⟩,
  ⟨1372,1377,0,.geometry,3415773513,1483505⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 53916286198 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,0,.geometry,3398574805,1398667⟩,
  ⟨1410,1415,0,.geometry,3485899421,1357070⟩,
  ⟨1415,1420,0,.geometry,3404717422,1254877⟩,
  ⟨1420,1425,0,.geometry,3502968095,1221274⟩,
  ⟨1425,1429,0,.geometry,3430208673,1131271⟩,
  ⟨1429,1433,0,.geometry,3431085645,1069715⟩,
  ⟨1433,1439,0,.geometry,3553469892,1047035⟩,
  ⟨1439,1443,0,.geometry,3574855845,995298⟩,
  ⟨1443,1476,0,.geometry,3540270555,930558⟩,
  ⟨1476,1480,0,.geometry,3541517860,878919⟩,
  ⟨1480,1485,0,.geometry,3515278451,823101⟩,
  ⟨1485,1490,0,.geometry,3556562366,786178⟩,
  ⟨1490,1495,20,.geometry,3627991347,758646⟩,
  ⟨1495,1499,20,.geometry,3629628327,718713⟩,
  ⟨1499,1539,20,.geometry,3561742984,667497⟩,
  ⟨1539,1544,20,.geometry,3639354794,645724⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 56409811025 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,20,.geometry,3647828195,612245⟩,
  ⟨1549,1554,20,.geometry,3652977926,579924⟩,
  ⟨1554,1600,20,.geometry,3631972030,544969⟩,
  ⟨1600,1605,20,.geometry,3698141085,524566⟩,
  ⟨1605,1610,20,.geometry,3673898740,492477⟩,
  ⟨1610,1615,20,.geometry,3684986658,466381⟩,
  ⟨1615,1666,20,.geometry,3731202889,445884⟩,
  ⟨1666,1671,20,.geometry,3762078590,424303⟩,
  ⟨1671,1674,20,.geometry,2017379256,217416⟩,
  ⟨1674,1676,20,.off,1727173518,0⟩,
  ⟨1676,1729,20,.off,3815531968,0⟩,
  ⟨1729,1734,20,.off,3815218904,0⟩,
  ⟨1734,1739,20,.off,3853292546,0⟩,
  ⟨1739,1795,20,.off,3868514888,0⟩,
  ⟨1795,1800,20,.off,3891563818,0⟩,
  ⟨1800,1856,20,.off,3930466819,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 56406535995 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3937674217,0⟩,
  ⟨1861,1920,20,.off,4035343672,0⟩,
  ⟨1920,1925,20,.off,4090642677,0⟩,
  ⟨1925,1985,20,.off,4054401248,0⟩,
  ⟨1985,1991,20,.off,4152362279,0⟩,
  ⟨1991,2051,20,.off,4170532193,0⟩,
  ⟨2051,2058,20,.off,4256464142,0⟩,
  ⟨2058,2122,19,.off,4311964198,0⟩,
  ⟨2122,2180,19,.off,4258705243,0⟩,
  ⟨2180,2184,19,.off,4344369516,0⟩,
  ⟨2184,2244,19,.off,4361422116,0⟩,
  ⟨2244,2306,19,.off,4387422504,0⟩,
  ⟨2306,2369,19,.off,4471173520,0⟩,
  ⟨2369,2433,19,.off,4469186846,0⟩,
  ⟨2433,2497,19,.off,4507555925,0⟩,
  ⟨2497,2561,19,.off,4548378571,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 68357598867 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4581890152,0⟩,
  ⟨2625,2689,19,.off,4654667058,0⟩,
  ⟨2689,2754,19,.off,4709449829,0⟩,
  ⟨2754,3527,19,.off,1770016200,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 2635123 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 2635123 15716023239 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141963853092 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75479009136) (y := 66484843956) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 215509917587 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73546064495) (y := 141963853092) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 116884524929 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59783920101) (y := 57100604828) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 106240303423 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 53654084253) (y := 52586219170) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 223124828352 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 116884524929) (y := 106240303423) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 438634745939 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 215509917587) (y := 223124828352) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 102905288122 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 51325984217) (y := 51579303905) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 106523821601 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 52607535403) (y := 53916286198) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 209429109723 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 102905288122) (y := 106523821601) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 112816347020 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 56409811025) (y := 56406535995) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_2635123 (atoms : Atoms) : Ideal.Paid params 1023986 2635123 84073622106 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 2635123)
    (x := 68357598867) (y := 15716023239) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_2635123 (atoms : Atoms) : Ideal.Paid params 225653 2635123 196889969126 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 2635123)
    (x := 112816347020) (y := 84073622106) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_2635123 atoms)

private theorem M9948_2635123 (atoms : Atoms) : Ideal.Paid params 9948 2635123 406319078849 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 2635123)
    (x := 209429109723) (y := 196889969126) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_2635123 atoms)

private theorem M53_2635123 (atoms : Atoms) : Ideal.Paid params 53 2635123 844953824788 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 2635123)
    (x := 438634745939) (y := 406319078849) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_2635123 atoms)

private theorem budget : ticks 154246120946 ≤ params.sharpMainLo - ticks 844953824788 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 154246120946 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 844953824788) (amount := 154246120946)
    valid logRange (M53_2635123 atoms) budget

end Ideal.G602
