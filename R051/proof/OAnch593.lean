import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G593 and Blocks.VerifiedGroups.V593. -/
namespace Ideal.G593

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨284662362484296908,296048856983668784,47,2212243⟩
def heads : Array DesignQuote := #[
  ⟨1,4,983323925086837991,328107315464562530,7537584584467491819955262⟩,
  ⟨1,5,1905057624471498075,519718542999641698,7001824895865635783732952⟩,
  ⟨2,5,2451983617601164566,587751293450299020,6872503591720360188782739⟩,
  ⟨2,6,4468246884830875674,923447705286335191,6467219861765076851036983⟩,
  ⟨2,7,7206183626798864420,1354895907511389856,6141607292399293656608768⟩,
  ⟨2,8,10786369958111967504,1890096011387461341,5900389470219226029014946⟩,
  ⟨2,9,15330579368478412246,2534904979104526402,5727056335407625773677572⟩,
  ⟨2,10,20759670422899834111,3283778024068030603,5577155189215854790681247⟩,
  ⟨2,11,27234461276396628137,4144045937032874079,5461474803399755799728373⟩,
  ⟨2,12,34730193188325266845,5113683957059617795,5364290383173049329028832⟩,
  ⟨2,13,43210879040892893686,6190938407300977080,5277672015630475889355216⟩,
  ⟨3,13,72297020050071391826,9024526360662724014,5101274595341340338979172⟩,
  ⟨4,13,126374263776263032640,13672962437343532620,5045704621941868246427070⟩,
  ⟨5,13,217087754805652694384,20600891520022015305,5020090147978084840436663⟩,
  ⟨6,13,366453084325200879850,30751747858911969683,5009088210095646943692361⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨26,27,14,.progression 11,10937549993,250054966⟩,
  ⟨27,28,15,.geometry,0,0⟩,
  ⟨28,29,15,.geometry,0,0⟩,
  ⟨29,31,14,.progression 11,9681482349,199424172⟩,
  ⟨31,32,15,.geometry,0,0⟩,
  ⟨32,33,15,.geometry,0,0⟩,
  ⟨33,35,13,.progression 10,8685292176,163554205⟩,
  ⟨35,66,13,.progression 10,8399180385,153686349⟩,
  ⟨66,67,15,.geometry,0,0⟩,
  ⟨67,70,13,.progression 10,7638185271,128919781⟩,
  ⟨70,72,13,.progression 9,7201922386,115734990⟩,
  ⟨72,75,13,.progression 9,7004119088,109949571⟩,
  ⟨75,76,15,.geometry,0,0⟩,
  ⟨76,79,13,.progression 8,6467667329,94996658⟩,
  ⟨79,80,13,.progression 8,6154607605,86680764⟩,
  ⟨80,81,15,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 89 47 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 47 89 73473008038 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨81,82,13,.progression 8,5735502174,76156105⟩,
  ⟨82,83,15,.geometry,0,0⟩,
  ⟨83,84,13,.progression 7,5260298571,64957425⟩,
  ⟨84,85,13,.progression 7,10005930330,118563206⟩,
  ⟨85,86,13,.progression 7,9449157311,106898022⟩,
  ⟨86,87,13,.progression 6,4515015271,49213882⟩,
  ⟨87,88,15,.geometry,0,0⟩,
  ⟨88,89,15,.geometry,0,0⟩,
  ⟨89,90,13,.progression 5,7910030139,77362507⟩,
  ⟨90,91,13,.progression 5,3723829837,34620798⟩,
  ⟨91,92,13,.progression 5,3669549837,33697512⟩,
  ⟨92,93,13,.progression 5,6803860848,58769612⟩,
  ⟨93,94,13,.progression 5,3250744125,27090308⟩,
  ⟨94,95,13,.progression 5,3131916210,25363849⟩,
  ⟨95,96,13,.progression 4,6007902112,47024547⟩,
  ⟨96,97,13,.progression 4,5674815187,42392938⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 182 89 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 89 182 75900662663 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨97,98,15,.geometry,0,0⟩,
  ⟨98,99,13,.progression 4,10485170596,73605003⟩,
  ⟨99,128,15,.geometry,0,0⟩,
  ⟨128,129,12,.progression 4,2423059938,16035296⟩,
  ⟨129,130,12,.progression 3,6780820374,42433065⟩,
  ⟨130,131,12,.progression 3,6458798244,38900302⟩,
  ⟨131,132,12,.progression 3,2039042590,11780860⟩,
  ⟨132,133,12,.progression 3,3938470521,22177247⟩,
  ⟨133,134,12,.progression 2,5642345106,30651974⟩,
  ⟨134,135,12,.progression 2,3633101688,19177397⟩,
  ⟨135,136,12,.progression 2,1748593985,8947797⟩,
  ⟨136,137,12,.progression 2,6574714702,32049526⟩,
  ⟨137,138,12,.progression 1,1550261571,7211861⟩,
  ⟨138,139,12,.progression 1,4472775553,20183812⟩,
  ⟨139,140,12,.progression 1,4284399209,18710815⟩,
  ⟨140,141,12,.progression 1,4075833823,17156471⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 388 182 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 182 388 64466409326 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨141,142,12,.progression 1,3899739361,15906011⟩,
  ⟨142,143,12,.progression 0,3709070163,14578673⟩,
  ⟨143,144,12,.progression 0,4720555787,17872657⟩,
  ⟨144,145,12,.progression 0,5611488416,20425298⟩,
  ⟨145,146,12,.progression 0,3187779776,11130603⟩,
  ⟨146,147,12,.progression 0,3076310008,10464174⟩,
  ⟨147,148,12,.progression 0,2935563264,9656995⟩,
  ⟨148,149,12,.progression 0,2794337754,8887010⟩,
  ⟨149,150,12,.progression 0,4470613728,13840409⟩,
  ⟨150,151,12,.progression 18,5107516863,15209905⟩,
  ⟨151,152,12,.progression 18,4039123275,11539859⟩,
  ⟨152,153,11,.progression 18,3876667991,10733855⟩,
  ⟨153,154,11,.progression 18,2952600620,7888674⟩,
  ⟨154,155,11,.progression 18,4213867173,10873733⟩,
  ⟨155,156,11,.progression 18,2699087841,6779877⟩,
  ⟨156,157,11,.progression 18,4472908627,10850157⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 835 388 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 388 835 61963868537 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨157,158,11,.progression 18,3057705268,7222159⟩,
  ⟨158,159,11,.progression 18,3520914238,8120692⟩,
  ⟨159,160,11,.progression 18,3349864937,7521357⟩,
  ⟨160,161,11,.progression 18,3725099467,8165973⟩,
  ⟨161,162,11,.progression 18,4563107206,9784038⟩,
  ⟨162,163,11,.progression 18,3861360421,8113252⟩,
  ⟨163,192,11,.progression 17,2771759596,5682035⟩,
  ⟨192,193,11,.progression 17,3519565931,6994175⟩,
  ⟨193,194,11,.progression 17,3364257411,6506034⟩,
  ⟨194,195,11,.progression 17,3642707269,6891614⟩,
  ⟨195,196,11,.progression 17,2300616755,4229112⟩,
  ⟨196,197,11,.progression 17,5107351736,9163109⟩,
  ⟨197,198,11,.progression 17,3130976660,5500002⟩,
  ⟨198,199,11,.progression 17,4324097403,7460919⟩,
  ⟨199,200,11,.progression 17,3161691152,5358814⟩,
  ⟨200,201,11,.progression 17,3030013158,5069950⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1811 835 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 835 1811 56542871843 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨201,202,11,.progression 17,3179033689,5255765⟩,
  ⟨202,256,11,.progression 17,3039914011,4980428⟩,
  ⟨256,257,11,.progression 17,3960747116,6444589⟩,
  ⟨257,258,11,.progression 17,2785232411,4512900⟩,
  ⟨258,260,11,.progression 16,3614092130,5772891⟩,
  ⟨260,261,11,.progression 16,3912237603,6138197⟩,
  ⟨261,262,11,.progression 16,2860608491,4419840⟩,
  ⟨262,264,11,.progression 16,2940583422,4481959⟩,
  ⟨264,265,11,.progression 16,4626374062,6977980⟩,
  ⟨265,266,11,.progression 16,2878140129,4302573⟩,
  ⟨266,267,11,.progression 16,3302869073,4907995⟩,
  ⟨267,269,11,.progression 16,2629865842,3893833⟩,
  ⟨269,270,11,.progression 16,3533759300,5226618⟩,
  ⟨270,271,10,.progression 16,3529037750,5232283⟩,
  ⟨271,273,10,.progression 16,3381716041,5039110⟩,
  ⟨273,274,10,.progression 16,3517534788,5284510⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3942 1811 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1811 3942 53774617329 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨274,275,10,.progression 16,3221216214,4889373⟩,
  ⟨275,277,10,.progression 16,3217415799,4943340⟩,
  ⟨277,278,10,.progression 16,3200510953,4992516⟩,
  ⟨278,279,10,.progression 16,3184139685,5051211⟩,
  ⟨279,281,9,.progression 16,3506065597,5674528⟩,
  ⟨281,282,9,.progression 16,2910474284,4809796⟩,
  ⟨282,283,9,.progression 16,3420632670,5792096⟩,
  ⟨283,284,9,.progression 16,3172450444,5506802⟩,
  ⟨284,286,9,.progression 16,3236675931,5765245⟩,
  ⟨286,287,8,.progression 16,3557028821,6530920⟩,
  ⟨287,288,8,.progression 16,3037613538,5759353⟩,
  ⟨288,290,8,.progression 16,3420320579,6693752⟩,
  ⟨290,291,8,.progression 16,2701050497,5463017⟩,
  ⟨291,320,8,.progression 16,3601359285,7541577⟩,
  ⟨320,322,8,.progression 16,2992229991,6501196⟩,
  ⟨322,323,7,.progression 16,3009693181,6778534⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 8595 3942 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3942 8595 51481570725 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨323,325,7,.progression 16,3561633606,8339864⟩,
  ⟨325,326,7,.progression 16,3461575079,8453094⟩,
  ⟨326,327,7,.progression 16,3249288326,8258191⟩,
  ⟨327,328,7,.progression 16,3050498066,8071561⟩,
  ⟨328,330,7,.progression 16,3092868124,8523338⟩,
  ⟨330,331,7,.progression 16,3122198341,8978101⟩,
  ⟨331,332,7,.progression 16,3038836471,9122495⟩,
  ⟨332,334,6,.progression 16,3460977785,10843683⟩,
  ⟨334,335,6,.progression 16,3215011188,10526031⟩,
  ⟨335,336,6,.progression 16,3121010094,10684808⟩,
  ⟨336,340,6,.progression 16,3028414337,10848425⟩,
  ⟨340,341,6,.progression 16,3447019051,12904749⟩,
  ⟨341,345,6,.progression 16,3299554083,12921938⟩,
  ⟨345,349,5,.progression 16,2961424209,12154443⟩,
  ⟨349,352,5,.progression 16,3202563132,13759092⟩,
  ⟨352,384,5,.progression 15,3241738071,14556548⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 18749 8595 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 8595 18749 51723556324 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨384,389,5,.progression 15,2960192048,13925167⟩,
  ⟨389,394,5,.progression 15,3256988244,15990538⟩,
  ⟨394,398,5,.progression 15,3297520203,16956748⟩,
  ⟨398,402,5,.progression 15,3304477930,17771991⟩,
  ⟨402,407,5,.geometry,3246741217,16916389⟩,
  ⟨407,411,5,.geometry,3005660234,14858175⟩,
  ⟨411,418,5,.geometry,3214502040,15033107⟩,
  ⟨418,452,4,.geometry,3057681524,13561256⟩,
  ⟨452,458,4,.geometry,3375120060,14182502⟩,
  ⟨458,463,4,.geometry,3046927013,12132834⟩,
  ⟨463,470,4,.geometry,3113260897,11753836⟩,
  ⟨470,475,4,.geometry,3499161981,12506495⟩,
  ⟨475,482,4,.geometry,3151134540,10667775⟩,
  ⟨482,516,4,.geometry,3207627491,10276804⟩,
  ⟨516,522,4,.geometry,3130012376,9501684⟩,
  ⟨522,528,4,.geometry,3158674421,9079873⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 40917 18749 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 18749 40917 51240797393 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨528,533,4,.geometry,3479726768,9456015⟩,
  ⟨533,540,4,.geometry,3062592537,7871979⟩,
  ⟨540,546,3,.geometry,3133374367,7636327⟩,
  ⟨546,581,3,.geometry,3279497864,7573723⟩,
  ⟨581,589,3,.geometry,3281106515,7179509⟩,
  ⟨589,596,3,.geometry,3209093956,6649942⟩,
  ⟨596,604,3,.geometry,3332869858,6539574⟩,
  ⟨604,611,3,.geometry,3282559438,6103508⟩,
  ⟨611,647,3,.geometry,3155808817,5549304⟩,
  ⟨647,654,3,.geometry,3220431354,5360670⟩,
  ⟨654,662,3,.geometry,3177469261,5006738⟩,
  ⟨662,674,2,.geometry,3379908726,5040089⟩,
  ⟨674,716,2,.geometry,3253057278,4597576⟩,
  ⟨716,728,2,.geometry,3333183668,4463646⟩,
  ⟨728,769,2,.geometry,3274303966,4156774⟩,
  ⟨769,782,2,.geometry,3230507160,3883567⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 89305 40917 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 40917 89305 52182560474 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨782,795,2,.geometry,3372096070,3839821⟩,
  ⟨795,837,2,.geometry,3271598355,3529053⟩,
  ⟨837,852,1,.geometry,3287417552,3358914⟩,
  ⟨852,866,1,.geometry,3295125043,3187961⟩,
  ⟨866,910,1,.geometry,3283663212,3008285⟩,
  ⟨910,924,1,.geometry,3275128607,2840659⟩,
  ⟨924,968,1,.geometry,3386784416,2780927⟩,
  ⟨968,981,1,.geometry,3327029261,2584078⟩,
  ⟨981,1024,1,.geometry,3381224560,2483493⟩,
  ⟨1024,1037,1,.geometry,3279116333,2278780⟩,
  ⟨1037,1051,1,.geometry,3453713854,2267734⟩,
  ⟨1051,1097,1,.geometry,3320712003,2060792⟩,
  ⟨1097,1155,1,.geometry,3310910193,1941477⟩,
  ⟨1155,1182,0,.geometry,3428336181,1902216⟩,
  ⟨1182,1238,0,.geometry,3399435729,1786823⟩,
  ⟨1238,1291,0,.geometry,3426679870,1706465⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 194929 89305 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 89305 194929 53540528717 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1291,1345,0,.geometry,3372362685,1589792⟩,
  ⟨1345,1372,0,.geometry,3481494923,1553329⟩,
  ⟨1372,1377,0,.geometry,3410432836,1438954⟩,
  ⟨1377,1410,0,.geometry,3396449845,1356664⟩,
  ⟨1410,1415,0,.geometry,3487214728,1316316⟩,
  ⟨1415,1420,0,.geometry,3409480868,1217193⟩,
  ⟨1420,1425,0,.geometry,3511627539,1184598⟩,
  ⟨1425,1429,0,.geometry,3442488227,1097298⟩,
  ⟨1429,1433,0,.geometry,3447336850,1037591⟩,
  ⟨1433,1439,0,.geometry,3574560355,1015592⟩,
  ⟨1439,1443,0,.geometry,3600504336,965409⟩,
  ⟨1443,1476,18,.geometry,3567748490,902613⟩,
  ⟨1476,1480,18,.geometry,3557973273,852525⟩,
  ⟨1480,1485,18,.geometry,3520218072,798383⟩,
  ⟨1485,1490,18,.geometry,3549853583,762569⟩,
  ⟨1490,1495,18,.geometry,3621731269,735864⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 425493 194929 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 194929 425493 55969302569 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1495,1499,18,.geometry,3626797520,697130⟩,
  ⟨1499,1539,18,.geometry,3562486351,647452⟩,
  ⟨1539,1544,18,.geometry,3643815115,626333⟩,
  ⟨1544,1549,18,.geometry,3656193370,593860⟩,
  ⟨1549,1554,18,.geometry,3665390297,562509⟩,
  ⟨1554,1600,18,.geometry,3648511647,528604⟩,
  ⟨1600,1605,18,.geometry,3719377077,508813⟩,
  ⟨1605,1610,18,.geometry,3699521720,477688⟩,
  ⟨1610,1615,18,.geometry,3715437505,452375⟩,
  ⟨1615,1616,18,.geometry,750386709,88133⟩,
  ⟨1616,1666,18,.off,3016020235,0⟩,
  ⟨1666,1671,18,.off,3803314812,0⟩,
  ⟨1671,1676,18,.off,3791826265,0⟩,
  ⟨1676,1729,18,.off,3868359149,0⟩,
  ⟨1729,1734,18,.off,3873812332,0⟩,
  ⟨1734,1739,18,.off,3918491312,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 884559 425493 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 425493 884559 55964924313 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1739,1795,18,.off,3940180495,0⟩,
  ⟨1795,1800,18,.off,3970100055,0⟩,
  ⟨1800,1856,18,.off,4016497548,0⟩,
  ⟨1856,1861,18,.off,4030711648,0⟩,
  ⟨1861,1920,18,.off,4137920225,0⟩,
  ⟨1920,1925,18,.off,4202178331,0⟩,
  ⟨1925,1985,18,.off,4172554254,0⟩,
  ⟨1985,1991,17,.off,4254643572,0⟩,
  ⟨1991,2051,17,.off,4250152777,0⟩,
  ⟨2051,2058,17,.off,4313699500,0⟩,
  ⟨2058,2122,17,.off,4361931940,0⟩,
  ⟨2122,2180,17,.off,4314182532,0⟩,
  ⟨2180,2184,17,.off,4407429953,0⟩,
  ⟨2184,2244,17,.off,4431426987,0⟩,
  ⟨2244,2306,17,.off,4464790226,0⟩,
  ⟨2306,2369,17,.off,4557295192,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1930871 884559 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 884559 1930871 67825695235 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2369,2433,17,.off,4562780026,0⟩,
  ⟨2433,2497,17,.off,4609710993,0⟩,
  ⟨2497,3526,17,.off,3678836011,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 2212243 1930871 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 1930871 2212243 12851327030 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M89_388 (atoms : Atoms) : Ideal.Paid params 89 388 140367071989 [] :=
  Ideal.Paid.append (o := params) (a := 89) (b := 182) (c := 388)
    (x := 75900662663) (y := 64466409326) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M47_388 (atoms : Atoms) : Ideal.Paid params 47 388 213840080027 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 89) (c := 388)
    (x := 73473008038) (y := 140367071989) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M89_388 atoms)

private theorem M388_1811 (atoms : Atoms) : Ideal.Paid params 388 1811 118506740380 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 835) (c := 1811)
    (x := 61963868537) (y := 56542871843) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1811_8595 (atoms : Atoms) : Ideal.Paid params 1811 8595 105256188054 [] :=
  Ideal.Paid.append (o := params) (a := 1811) (b := 3942) (c := 8595)
    (x := 53774617329) (y := 51481570725) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M388_8595 (atoms : Atoms) : Ideal.Paid params 388 8595 223762928434 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 1811) (c := 8595)
    (x := 118506740380) (y := 105256188054) (xs := []) (ys := [])
    (by decide) (by decide) (M388_1811 atoms) (M1811_8595 atoms)

private theorem M47_8595 (atoms : Atoms) : Ideal.Paid params 47 8595 437603008461 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 388) (c := 8595)
    (x := 213840080027) (y := 223762928434) (xs := []) (ys := [])
    (by decide) (by decide) (M47_388 atoms) (M388_8595 atoms)

private theorem M8595_40917 (atoms : Atoms) : Ideal.Paid params 8595 40917 102964353717 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 18749) (c := 40917)
    (x := 51723556324) (y := 51240797393) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M40917_194929 (atoms : Atoms) : Ideal.Paid params 40917 194929 105723089191 [] :=
  Ideal.Paid.append (o := params) (a := 40917) (b := 89305) (c := 194929)
    (x := 52182560474) (y := 53540528717) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M8595_194929 (atoms : Atoms) : Ideal.Paid params 8595 194929 208687442908 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 40917) (c := 194929)
    (x := 102964353717) (y := 105723089191) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_40917 atoms) (M40917_194929 atoms)

private theorem M194929_884559 (atoms : Atoms) : Ideal.Paid params 194929 884559 111934226882 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 425493) (c := 884559)
    (x := 55969302569) (y := 55964924313) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M884559_2212243 (atoms : Atoms) : Ideal.Paid params 884559 2212243 80677022265 [] :=
  Ideal.Paid.append (o := params) (a := 884559) (b := 1930871) (c := 2212243)
    (x := 67825695235) (y := 12851327030) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M194929_2212243 (atoms : Atoms) : Ideal.Paid params 194929 2212243 192611249147 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 884559) (c := 2212243)
    (x := 111934226882) (y := 80677022265) (xs := []) (ys := [])
    (by decide) (by decide) (M194929_884559 atoms) (M884559_2212243 atoms)

private theorem M8595_2212243 (atoms : Atoms) : Ideal.Paid params 8595 2212243 401298692055 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 194929) (c := 2212243)
    (x := 208687442908) (y := 192611249147) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_194929 atoms) (M194929_2212243 atoms)

private theorem M47_2212243 (atoms : Atoms) : Ideal.Paid params 47 2212243 838901700516 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 8595) (c := 2212243)
    (x := 437603008461) (y := 401298692055) (xs := []) (ys := [])
    (by decide) (by decide) (M47_8595 atoms) (M8595_2212243 atoms)

private theorem budget : ticks 160668867066 ≤ params.sharpMainLo - ticks 838901700516 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 160668867066 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 838901700516) (amount := 160668867066)
    valid logRange (M47_2212243 atoms) budget

end Ideal.G593
