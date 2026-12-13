import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G644 and Blocks.VerifiedGroups.V644. -/
namespace Ideal.G644

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1857318095915027948,1924181547367968954,59,4963147⟩
def heads : Array DesignQuote := #[
  ⟨1,4,401233266266143678,133880177151566908,7856166571270194689515032⟩,
  ⟨1,5,777335399584153435,212064795041917662,7297762574782852419917150⟩,
  ⟨2,5,1000501853482116588,239824726787255682,7162975403216942216910765⟩,
  ⟨2,6,1823213362050057398,376801541894592100,6740562035184491491417539⟩,
  ⟨2,7,2940394878584823265,552848703975786381,6401187192491753301705033⟩,
  ⟨2,8,4401246005499219679,771230560585759961,6149774107866378588629811⟩,
  ⟨2,9,6255454919325936820,1034336973512427801,5969114910726958825578929⟩,
  ⟨2,10,8470728920863224257,1339905460401516524,5812878073778737031361277⟩,
  ⟨2,11,11112687884228926416,1690927260761165352,5692308364767069598299404⟩,
  ⟨2,12,14171229302757616383,2086576195653919449,5591016367990456955133346⟩,
  ⟨2,13,17631669067887427632,2526136698690627609,5500737006489396573004401⟩,
  ⟨2,14,21528395207201163536,3010822946233635223,5423689943255922594232974⟩,
  ⟨3,13,29499912420507019164,3682347606800019576,5316884009417960228197596⟩,
  ⟨3,14,36354104290760533354,4439740972173231422,5221283595851421565063605⟩,
  ⟨3,15,44062036408712935640,5273823575369616926,5140336444720096249309437⟩,
  ⟨4,15,79033349887264883805,8225369036460635290,5068122549639835600820601⟩,
  ⟨5,15,140412905710122292244,12840430991455062360,5032922797959026755838074⟩,
  ⟨6,15,247807799025684216888,20041511236239413465,5016754316416926588115587⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8682388293,158884361⟩,
  ⟨35,66,17,.progression 14,8396464941,149268202⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7635970133,125131573⟩,
  ⟨70,72,17,.progression 14,7199993872,112297612⟩,
  ⟨72,75,17,.progression 14,7002320387,106755876⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 13,6466220598,92265551⟩,
  ⟨79,80,17,.progression 13,6153366090,84320211⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 11,5734535131,74091306⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 10,5259642433,63134278⟩,
  ⟨84,85,17,.progression 10,10004954373,115057878⟩,
  ⟨85,86,17,.progression 10,9448544929,103536035⟩,
  ⟨86,87,17,.progression 9,4514845783,47599996⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87731589842 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,16,.progression 8,7907268176,74518996⟩,
  ⟨90,91,16,.progression 8,3721809865,33340624⟩,
  ⟨91,92,16,.progression 8,3667378695,32449496⟩,
  ⟨92,93,16,.progression 7,6798029639,56423774⟩,
  ⟨93,94,16,.progression 7,3247405482,25946594⟩,
  ⟨94,95,16,.progression 7,3128243663,24241772⟩,
  ⟨95,96,16,.progression 7,5999835217,44955454⟩,
  ⟨96,97,16,.progression 6,5665805747,40467426⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10464685288,70049697⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2417932627,15149926⟩,
  ⟨129,130,16,.progression 5,6766658577,40048946⟩,
  ⟨130,131,16,.progression 5,6445440287,36686428⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66724772396 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2034874013,11099934⟩,
  ⟨132,133,16,.progression 4,3930481300,20852543⟩,
  ⟨133,134,16,.progression 4,5631022199,28764984⟩,
  ⟨134,135,16,.progression 4,3625872803,18005702⟩,
  ⟨135,136,16,.progression 4,1745148570,8405944⟩,
  ⟨136,137,16,.progression 4,6561975905,30138992⟩,
  ⟨137,138,16,.progression 3,1547308743,6798558⟩,
  ⟨138,139,16,.progression 3,4464358397,18995122⟩,
  ⟨139,140,16,.progression 3,4276448663,17573835⟩,
  ⟨140,141,16,.progression 3,4068399360,16073716⟩,
  ⟨141,142,16,.progression 3,3892740112,14866572⟩,
  ⟨142,143,15,.progression 2,3701235147,13613777⟩,
  ⟨143,144,15,.progression 2,4709004541,16661197⟩,
  ⟨144,145,15,.progression 2,5595622120,19002472⟩,
  ⟨145,146,15,.progression 2,3177371426,10330384⟩,
  ⟨146,147,15,.progression 1,3065345486,9684977⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62288077494 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2923893618,8900436⟩,
  ⟨148,149,15,.progression 1,2781956526,8151738⟩,
  ⟨149,150,15,.progression 1,4449032752,12641417⟩,
  ⟨150,151,15,.progression 1,5080309036,13927825⟩,
  ⟨151,152,15,.progression 0,4015336101,10596637⟩,
  ⟨152,153,15,.progression 0,3852671303,9832894⟩,
  ⟨153,154,15,.progression 0,2934354928,7204350⟩,
  ⟨154,155,15,.progression 0,4187873401,9897013⟩,
  ⟨155,156,15,.progression 0,2682462371,6152934⟩,
  ⟨156,157,15,.progression 0,4445412954,9804979⟩,
  ⟨157,158,15,.progression 0,3038940590,6502430⟩,
  ⟨158,159,15,.progression 0,3499341711,7284547⟩,
  ⟨159,160,15,.progression 21,3329381216,6676800⟩,
  ⟨160,161,15,.progression 21,3702365889,7146422⟩,
  ⟨161,162,15,.progression 21,4535315711,8431932⟩,
  ⟨162,163,15,.progression 21,3837892248,6876727⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59436569436 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2754945818,4781682⟩,
  ⟨192,193,15,.progression 21,3498262072,5868416⟩,
  ⟨193,194,15,.progression 21,3343935077,5442799⟩,
  ⟨194,195,14,.progression 21,3620043071,5750124⟩,
  ⟨195,196,14,.progression 21,2284399017,3514655⟩,
  ⟨196,197,14,.progression 21,5067235508,7585502⟩,
  ⟨197,198,14,.progression 21,3103850397,4535208⟩,
  ⟨198,199,14,.progression 21,4283161883,6128208⟩,
  ⟨199,200,14,.progression 21,3128738752,4381316⟩,
  ⟨200,201,14,.progression 20,2995881164,4099860⟩,
  ⟨201,202,14,.progression 20,3140099555,4167003⟩,
  ⟨202,256,14,.progression 20,2999715459,3872354⟩,
  ⟨256,257,14,.progression 20,3904240410,4908239⟩,
  ⟨257,258,14,.progression 20,2742692897,3370004⟩,
  ⟨258,260,14,.progression 20,3554371443,4259419⟩,
  ⟨260,261,14,.progression 20,3842827981,4509017⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54341574310 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2806287475,3232183⟩,
  ⟨262,264,14,.progression 20,2880742922,3261758⟩,
  ⟨264,265,14,.progression 20,4526086571,5054631⟩,
  ⟨265,266,14,.progression 20,2811376646,3100395⟩,
  ⟨266,267,14,.progression 20,3221262235,3518764⟩,
  ⟨267,269,14,.progression 20,2560636033,2776997⟩,
  ⟨269,270,14,.progression 20,3435341399,3709618⟩,
  ⟨270,271,14,.progression 19,3427983697,3655512⟩,
  ⟨271,273,14,.progression 19,3284419708,3444316⟩,
  ⟨273,274,14,.progression 19,3415766202,3523692⟩,
  ⟨274,275,14,.progression 19,3127499775,3183469⟩,
  ⟨275,277,14,.progression 19,3123282279,3145414⟩,
  ⟨277,278,14,.progression 19,3106289036,3100764⟩,
  ⟨278,279,14,.progression 19,3089811247,3065485⟩,
  ⟨279,281,14,.progression 19,3401563708,3361722⟩,
  ⟨281,282,14,.progression 19,2825299901,2788909⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 51097572463 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3322604485,3283732⟩,
  ⟨283,284,13,.progression 19,3081374175,3057971⟩,
  ⟨284,286,13,.progression 19,3143385630,3139279⟩,
  ⟨286,287,13,.progression 19,3455675317,3483577⟩,
  ⟨287,288,13,.progression 19,2953387327,3012390⟩,
  ⟨288,290,13,.progression 19,3328065797,3439858⟩,
  ⟨290,291,12,.progression 19,2629073936,2760598⟩,
  ⟨291,320,12,.progression 19,3505284540,3749467⟩,
  ⟨320,322,11,.progression 19,2909758058,3181640⟩,
  ⟨322,323,11,.progression 19,2925577117,3271667⟩,
  ⟨323,325,11,.progression 19,3461974115,3970773⟩,
  ⟨325,326,10,.progression 19,3364577989,3971033⟩,
  ⟨326,327,10,.progression 19,3155955961,3834483⟩,
  ⟨327,328,10,.progression 19,2960653704,3707687⟩,
  ⟨328,330,10,.progression 19,2999432825,3876402⟩,
  ⟨330,331,10,.progression 19,3025323676,4044492⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 50277889701 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2941950222,4073535⟩,
  ⟨332,334,9,.progression 19,3348041094,4804243⟩,
  ⟨334,335,9,.progression 19,3108681721,4629595⟩,
  ⟨335,336,9,.progression 19,3016337338,4667767⟩,
  ⟨336,340,9,.progression 19,2925359823,4709694⟩,
  ⟨340,341,8,.progression 19,3326925538,5571393⟩,
  ⟨341,345,8,.progression 19,3180023982,5550010⟩,
  ⟨345,349,8,.progression 19,2852514282,5195336⟩,
  ⟨349,352,8,.progression 19,3084513229,5856444⟩,
  ⟨352,384,8,.progression 19,3121954614,6182452⟩,
  ⟨384,389,8,.progression 19,2850515407,5906562⟩,
  ⟨389,394,7,.progression 19,3134643328,6775151⟩,
  ⟨394,398,7,.progression 19,3169894273,7176669⟩,
  ⟨398,402,7,.progression 19,3172785716,7514392⟩,
  ⟨402,407,7,.progression 19,3113393376,7721272⟩,
  ⟨407,411,7,.progression 19,2878577770,7460438⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 49319906666 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3074338730,8345996⟩,
  ⟨418,452,7,.progression 19,2921537606,8292295⟩,
  ⟨452,458,7,.progression 18,3226276452,9590454⟩,
  ⟨458,463,6,.progression 18,2912324907,9048525⟩,
  ⟨463,470,6,.progression 18,2973307460,9658773⟩,
  ⟨470,475,6,.progression 18,3338954142,11355019⟩,
  ⟨475,482,6,.progression 18,3004169715,10690123⟩,
  ⟨482,516,6,.geometry,3055141560,11209515⟩,
  ⟨516,522,6,.geometry,2978359875,10364046⟩,
  ⟨522,528,5,.geometry,3000563998,9903952⟩,
  ⟨528,533,5,.geometry,3297095589,10314232⟩,
  ⟨533,540,5,.geometry,2894242146,8586431⟩,
  ⟨540,546,5,.geometry,2959356837,8329391⟩,
  ⟨546,581,5,.geometry,3096299843,8261105⟩,
  ⟨581,589,5,.geometry,3096707578,7831113⟩,
  ⟨589,596,5,.geometry,3027602578,7253483⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 49005313469 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3143145664,7133098⟩,
  ⟨604,611,5,.geometry,3094457756,6657456⟩,
  ⟨611,647,5,.geometry,2973686355,6052952⟩,
  ⟨647,654,4,.geometry,3032874710,5847198⟩,
  ⟨654,662,4,.geometry,2985459065,5461144⟩,
  ⟨662,674,4,.geometry,3171201913,5497521⟩,
  ⟨674,716,4,.geometry,3053201930,5014846⟩,
  ⟨716,728,4,.geometry,3129492165,4868761⟩,
  ⟨728,769,4,.geometry,3075305528,4534038⟩,
  ⟨769,782,4,.geometry,3035311641,4236035⟩,
  ⟨782,795,4,.geometry,3169570506,4188318⟩,
  ⟨795,837,4,.geometry,3076334685,3849345⟩,
  ⟨837,852,4,.geometry,3094413360,3663765⟩,
  ⟨852,866,4,.geometry,3105817790,3477297⟩,
  ⟨866,910,3,.geometry,3094186443,3281313⟩,
  ⟨910,924,3,.geometry,3082932388,3098474⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 49394253460 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3184592079,3033321⟩,
  ⟨968,981,3,.geometry,3124848122,2818606⟩,
  ⟨981,1024,3,.geometry,3171993969,2708892⟩,
  ⟨1024,1037,3,.geometry,3072472996,2485600⟩,
  ⟨1037,1051,3,.geometry,3231908101,2473550⟩,
  ⟨1051,1097,3,.geometry,3103343439,2247827⟩,
  ⟨1097,1155,3,.geometry,3089944388,2117683⟩,
  ⟨1155,1182,2,.geometry,3201417898,2074859⟩,
  ⟨1182,1238,2,.geometry,3171693045,1948992⟩,
  ⟨1238,1291,2,.geometry,3194255191,1861341⟩,
  ⟨1291,1345,2,.geometry,3140661133,1734080⟩,
  ⟨1345,1372,2,.geometry,3239115137,1694307⟩,
  ⟨1372,1377,2,.geometry,3169726151,1569552⟩,
  ⟨1377,1410,2,.geometry,3153421684,1479793⟩,
  ⟨1410,1415,1,.geometry,3232886154,1435783⟩,
  ⟨1415,1420,1,.geometry,3154451212,1327663⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 50669742548 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,1,.geometry,3242079547,1292110⟩,
  ⟨1425,1429,1,.geometry,3171299002,1196887⟩,
  ⟨1429,1433,1,.geometry,3168514984,1131761⟩,
  ⟨1433,1439,1,.geometry,3277672653,1107765⟩,
  ⟨1439,1443,1,.geometry,3293379919,1053027⟩,
  ⟨1443,1476,1,.geometry,3257355150,984532⟩,
  ⟨1476,1480,1,.geometry,3254223480,929898⟩,
  ⟨1480,1485,1,.geometry,3225688937,870842⟩,
  ⟨1485,1490,1,.geometry,3259022561,831778⟩,
  ⟨1490,1495,0,.geometry,3324989893,802649⟩,
  ⟨1495,1499,0,.geometry,3325059497,760399⟩,
  ⟨1499,1539,0,.geometry,3261399728,706213⟩,
  ⟨1539,1544,0,.geometry,3330918002,683177⟩,
  ⟨1544,1549,0,.geometry,3337039963,647756⟩,
  ⟨1549,1554,0,.geometry,3340055099,613561⟩,
  ⟨1554,1600,0,.geometry,3319080588,576578⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 52401967936 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3377694737,554992⟩,
  ⟨1605,1610,0,.geometry,3353639320,521042⟩,
  ⟨1610,1615,0,.geometry,3361748079,493431⟩,
  ⟨1615,1666,0,.geometry,3401811469,471746⟩,
  ⟨1666,1671,0,.geometry,3427765083,448913⟩,
  ⟨1671,1676,0,.geometry,3410340714,421587⟩,
  ⟨1676,1729,0,.geometry,3471772720,405065⟩,
  ⟨1729,1734,0,.geometry,3469018183,381801⟩,
  ⟨1734,1739,21,.geometry,3486052277,363299⟩,
  ⟨1739,1795,21,.geometry,3481367044,343538⟩,
  ⟨1795,1800,21,.geometry,3482955869,325309⟩,
  ⟨1800,1856,21,.geometry,3497830760,309092⟩,
  ⟨1856,1861,21,.geometry,3483886626,291315⟩,
  ⟨1861,1920,21,.geometry,3548805272,280650⟩,
  ⟨1920,1925,21,.geometry,3574984680,267229⟩,
  ⟨1925,1984,21,.geometry,3462160644,244755⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1243795 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1243795 55297957241 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1984,1985,21,.off,58494175,0⟩,
  ⟨1985,1991,21,.off,3582005827,0⟩,
  ⟨1991,2051,21,.off,3573216287,0⟩,
  ⟨2051,2058,21,.off,3621397922,0⟩,
  ⟨2058,2122,21,.off,3656404268,0⟩,
  ⟨2122,2180,21,.off,3610800477,0⟩,
  ⟨2180,2184,21,.off,3682959493,0⟩,
  ⟨2184,2244,21,.off,3696920211,0⟩,
  ⟨2244,2306,21,.off,3718438506,0⟩,
  ⟨2306,2369,21,.off,3788866865,0⟩,
  ⟨2369,2433,21,.off,3786605990,0⟩,
  ⟨2433,2497,21,.off,3818510972,0⟩,
  ⟨2497,2561,21,.off,3852459416,0⟩,
  ⟨2561,2625,21,.off,3880180774,0⟩,
  ⟨2625,2689,21,.off,3941110348,0⟩,
  ⟨2689,2754,21,.off,3986759477,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1243795 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1243795 2587549 56255131008 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,4031882822,0⟩,
  ⟨2819,2884,21,.off,4083914923,0⟩,
  ⟨2884,3009,21,.off,4103276211,0⟩,
  ⟨3009,3076,20,.off,4157096995,0⟩,
  ⟨3076,3203,20,.off,4209244082,0⟩,
  ⟨3203,3328,20,.off,4217837270,0⟩,
  ⟨3328,3396,20,.off,4228579050,0⟩,
  ⟨3396,3530,20,.off,4287799744,0⟩,
  ⟨3530,3531,20,.off,4297902765,0⟩,
  ⟨3531,3532,20,.off,4368948811,0⟩,
  ⟨3532,3534,20,.off,4374934974,0⟩,
  ⟨3534,3535,20,.off,4445720647,0⟩,
  ⟨3535,3536,20,.off,4478093875,0⟩,
  ⟨3536,3537,20,.off,1596473110,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4963147 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 4963147 56881705279 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 129012849890 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66724772396) (y := 62288077494) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216744439732 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87731589842) (y := 129012849890) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113778143746 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59436569436) (y := 54341574310) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 101375462164 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 51097572463) (y := 50277889701) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 215153605910 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113778143746) (y := 101375462164) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 431898045642 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216744439732) (y := 215153605910) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 98325220135 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 49319906666) (y := 49005313469) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 100063996008 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 49394253460) (y := 50669742548) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 198389216143 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 98325220135) (y := 100063996008) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1243795 (atoms : Atoms) : Ideal.Paid params 261220 1243795 107699925177 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1243795)
    (x := 52401967936) (y := 55297957241) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1243795_4963147 (atoms : Atoms) : Ideal.Paid params 1243795 4963147 113136836287 [] :=
  Ideal.Paid.append (o := params) (a := 1243795) (b := 2587549) (c := 4963147)
    (x := 56255131008) (y := 56881705279) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_4963147 (atoms : Atoms) : Ideal.Paid params 261220 4963147 220836761464 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1243795) (c := 4963147)
    (x := 107699925177) (y := 113136836287) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1243795 atoms) (M1243795_4963147 atoms)

private theorem M11515_4963147 (atoms : Atoms) : Ideal.Paid params 11515 4963147 419225977607 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 4963147)
    (x := 198389216143) (y := 220836761464) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_4963147 atoms)

private theorem M59_4963147 (atoms : Atoms) : Ideal.Paid params 59 4963147 851124023249 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 4963147)
    (x := 431898045642) (y := 419225977607) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_4963147 atoms)

private theorem budget : ticks 148058064252 ≤ params.sharpMainLo - ticks 851124023249 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 148058064252 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 851124023249) (amount := 148058064252)
    valid logRange (M59_4963147 atoms) budget

end Ideal.G644
