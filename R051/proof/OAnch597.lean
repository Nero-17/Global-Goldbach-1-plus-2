import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G597 and Blocks.VerifiedGroups.V597. -/
namespace Ideal.G597

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨330000000000000000,343200000000000000,53,2635123⟩
def heads : Array DesignQuote := #[
  ⟨1,4,933576636343972720,311508058707114094,7705086461872170918877960⟩,
  ⟨1,5,1808678955693370311,493425494566255527,7157421002572433280036144⟩,
  ⟨2,5,2327935447727027227,558016404376916979,7025225891706979367212258⟩,
  ⟨2,6,4242194050187533936,876729619953733023,6610935856762565765415970⟩,
  ⟨2,7,6841615982375492062,1286350453056788563,6278087452619190734912970⟩,
  ⟨2,8,10240677298472309787,1794474281817587590,6031509234462686602064520⟩,
  ⟨2,9,14554990851392677598,2406661759216809171,5854324252262572759493635⟩,
  ⟨2,10,19709419044318734284,3117648614613095313,5701091969533511593659602⟩,
  ⟨2,11,25856644089097396290,3934394767182931557,5582840908511588282571043⟩,
  ⟨2,12,32973159811558370404,4854977890541434942,5483496834531078047921191⟩,
  ⟨2,13,41024799714529758252,5877733027997457684,5394953614402305129965966⟩,
  ⟨2,14,50091576759854461080,7005485285773663995,5319388225295329170339655⟩,
  ⟨3,13,68639445375983778622,8567967109727090519,5214636251492736639134767⟩,
  ⟨3,14,84587558356701531855,10330245454025620322,5120874307211325895983055⟩,
  ⟨4,14,149977068053708030937,15899948561851499619,5056818615144995213125146⟩,
  ⟨5,14,262479844286534690546,24425750376755312538,5026351462368028581600801⟩,
  ⟨6,14,454200373650443978065,37369082619063332502,5012755521259226751429514⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9699885799,202390913⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,15,.progression 11,8702159521,166119901⟩,
  ⟨35,66,15,.progression 11,8415704593,156179352⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,15,.progression 10,7653797730,131093782⟩,
  ⟨70,72,15,.progression 10,7217013491,117628159⟩,
  ⟨72,75,15,.progression 10,7018974805,111813893⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,15,.progression 9,6481885280,96545430⟩,
  ⟨79,80,15,.progression 8,6168454672,88143634⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 8,5748854510,77380763⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 7,5273092090,66032103⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73593150421 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 7,10030914958,120455414⟩,
  ⟨85,86,15,.progression 7,9473492049,108525469⟩,
  ⟨86,87,15,.progression 7,4526939020,49994971⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 6,7932584657,78558001⟩,
  ⟨90,91,15,.progression 5,3734842100,35176680⟩,
  ⟨91,92,15,.progression 5,3680500437,34232459⟩,
  ⟨92,93,15,.progression 5,6825153170,59643607⟩,
  ⟨93,94,15,.progression 5,3261219500,27475044⟩,
  ⟨94,95,15,.progression 5,3142258036,25709174⟩,
  ⟨95,96,15,.progression 4,6028299415,47762517⟩,
  ⟨96,97,15,.progression 4,5694841339,43025703⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,14,.progression 4,10524222176,74615676⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75560441572 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,14,.progression 4,2431899932,16233809⟩,
  ⟨129,130,14,.progression 3,6806311418,43060152⟩,
  ⟨130,131,14,.progression 3,6483612769,39446894⟩,
  ⟨131,132,14,.progression 3,2047075442,11935963⟩,
  ⟨132,133,14,.progression 3,3954244505,22455730⟩,
  ⟨133,134,14,.progression 3,5665452663,31095971⟩,
  ⟨134,135,14,.progression 2,3648239462,19471439⟩,
  ⟨135,136,14,.progression 2,1756021781,9080244⟩,
  ⟨136,137,14,.progression 2,6603557204,32494009⟩,
  ⟨137,138,14,.progression 1,1557279575,7314406⟩,
  ⟨138,139,14,.progression 1,4493463917,20458280⟩,
  ⟨139,140,14,.progression 1,4304701789,18951553⟩,
  ⟨140,141,14,.progression 1,4095710752,17361512⟩,
  ⟨141,142,14,.progression 1,3919258343,16082240⟩,
  ⟨142,143,14,.progression 1,3728203095,14763253⟩,
  ⟨143,144,14,.progression 0,4745613109,18125138⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66578976349 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 0,5642229798,20697103⟩,
  ⟨145,146,14,.progression 0,3205867081,11267895⟩,
  ⟨146,147,14,.progression 0,3094176077,10586131⟩,
  ⟨147,148,14,.progression 0,2953151137,9760327⟩,
  ⟨148,149,14,.progression 0,2811648104,8972504⟩,
  ⟨149,150,14,.progression 0,4499099711,13960310⟩,
  ⟨150,151,14,.progression 20,5141200411,15421770⟩,
  ⟨151,152,13,.progression 20,4066014141,11690429⟩,
  ⟨152,153,13,.progression 20,3901699073,10865917⟩,
  ⟨153,154,13,.progression 20,2972079656,7978237⟩,
  ⟨154,155,13,.progression 20,4242298490,10985899⟩,
  ⟨155,156,13,.progression 20,2717639713,6843763⟩,
  ⟨156,157,13,.progression 20,4504461767,10938309⟩,
  ⟨157,158,13,.progression 20,3079744699,7272757⟩,
  ⟨158,159,13,.progression 20,3546824070,8168562⟩,
  ⟨159,160,13,.progression 20,3375156721,7555042⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59926255604 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,13,.progression 20,3753947217,8190764⟩,
  ⟨161,162,13,.progression 20,4599384875,9798755⟩,
  ⟨162,163,13,.progression 20,3892910810,8112217⟩,
  ⟨163,192,13,.progression 20,2794979619,5721315⟩,
  ⟨192,193,13,.progression 19,3549900826,7046094⟩,
  ⟨193,194,13,.progression 19,3394043293,6546473⟩,
  ⟨194,195,13,.progression 19,3675716026,6926999⟩,
  ⟨195,196,13,.progression 19,2322174370,4244012⟩,
  ⟨196,197,13,.progression 19,5156743551,9180982⟩,
  ⟨197,198,13,.progression 19,3162200171,5502057⟩,
  ⟨198,199,13,.progression 19,4368513441,7452108⟩,
  ⟨199,200,13,.progression 19,3195292919,5342683⟩,
  ⟨200,201,13,.progression 19,3063166002,5046642⟩,
  ⟨201,202,13,.progression 19,3214980040,5222060⟩,
  ⟨202,256,13,.progression 19,3075392111,4939723⟩,
  ⟨256,257,13,.progression 19,4008509312,6380148⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 57333507615 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2819862032,4460077⟩,
  ⟨258,260,13,.progression 19,3660708626,5762484⟩,
  ⟨260,261,13,.progression 18,3964469947,6122615⟩,
  ⟨261,262,13,.progression 18,2900126748,4401128⟩,
  ⟨262,264,13,.progression 18,2982692674,4454841⟩,
  ⟨264,265,13,.progression 18,4694904450,6923653⟩,
  ⟨265,266,13,.progression 18,2922397327,4260758⟩,
  ⟨266,267,13,.progression 18,3355509471,4851158⟩,
  ⟨267,269,12,.progression 18,2672466121,3841267⟩,
  ⟨269,270,12,.progression 18,3590047269,5146961⟩,
  ⟨270,271,11,.progression 18,3585058368,5142144⟩,
  ⟨271,273,11,.progression 18,3436649034,4943547⟩,
  ⟨273,274,11,.progression 18,3576199179,5174149⟩,
  ⟨274,275,11,.progression 18,3276338760,4778453⟩,
  ⟨275,277,10,.progression 18,3272328597,4822792⟩,
  ⟨277,278,10,.progression 18,3254300658,4862051⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 54044007339 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,10,.progression 18,3236815626,4910977⟩,
  ⟨279,281,10,.progression 18,3563132973,5507570⟩,
  ⟨281,282,10,.progression 18,2959289249,4661332⟩,
  ⟨282,283,9,.progression 18,3478311758,5604729⟩,
  ⟨283,284,9,.progression 18,3225132590,5321314⟩,
  ⟨284,286,9,.progression 18,3289578794,5563910⟩,
  ⟨286,287,9,.progression 18,3615820905,6294508⟩,
  ⟨287,288,8,.progression 18,3089354352,5544025⟩,
  ⟨288,290,8,.progression 18,3477727063,6436455⟩,
  ⟨290,291,8,.progression 18,2745680872,5247655⟩,
  ⟨291,320,8,.progression 18,3659865088,7237216⟩,
  ⟨320,322,8,.progression 18,3039946712,6233016⟩,
  ⟨322,323,8,.progression 18,3058634432,6493667⟩,
  ⟨323,325,7,.progression 18,3621629764,7983129⟩,
  ⟨325,326,7,.progression 18,3518913837,8085356⟩,
  ⟨326,327,7,.progression 18,3302218991,7893767⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 52981071632 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,7,.progression 18,3099323315,7710764⟩,
  ⟨328,330,7,.progression 18,3141457649,8137891⟩,
  ⟨330,331,7,.progression 18,3170253275,8567641⟩,
  ⟨331,332,7,.progression 18,3084596048,8701300⟩,
  ⟨332,334,7,.progression 18,3514622231,10338672⟩,
  ⟨334,335,6,.progression 18,3267262434,10031921⟩,
  ⟨335,336,6,.progression 18,3170824603,10179610⟩,
  ⟨336,340,6,.progression 18,3075820920,10332098⟩,
  ⟨340,341,6,.progression 18,3499907838,12286990⟩,
  ⟨341,345,6,.progression 18,3349092070,12300049⟩,
  ⟨345,349,6,.progression 18,3007725674,11566617⟩,
  ⟨349,352,5,.progression 18,3255206378,13090815⟩,
  ⟨352,384,5,.progression 18,3294126595,13870291⟩,
  ⟨384,389,5,.progression 17,3007116507,13266838⟩,
  ⟨389,394,5,.progression 17,3307657480,15229816⟩,
  ⟨394,398,5,.progression 17,3347726352,16145113⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 51774475795 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,5,.progression 17,3353685540,16916787⟩,
  ⟨402,407,5,.geometry,3293938553,17355835⟩,
  ⟨407,411,5,.geometry,3048296048,15244154⟩,
  ⟨411,418,5,.geometry,3258865082,15423630⟩,
  ⟨418,452,5,.geometry,3099997323,13913544⟩,
  ⟨452,458,5,.geometry,3427074705,14550929⟩,
  ⟨458,463,4,.geometry,3093986614,12448015⟩,
  ⟨463,470,4,.geometry,3160339393,12059171⟩,
  ⟨470,475,4,.geometry,3550869425,12831383⟩,
  ⟨475,482,4,.geometry,3196582610,10944897⟩,
  ⟨482,516,4,.geometry,3252693625,10543770⟩,
  ⟨516,522,4,.geometry,3172804518,9748514⟩,
  ⟨522,528,4,.geometry,3200609001,9315746⟩,
  ⟨528,533,4,.geometry,3524455832,9701659⟩,
  ⟨533,540,4,.geometry,3100637561,8076474⟩,
  ⟨540,546,4,.geometry,3177590127,7834699⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 52109335164 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,3,.geometry,3329046395,7770469⟩,
  ⟨581,589,3,.geometry,3329563857,7366015⟩,
  ⟨589,596,3,.geometry,3255345891,6822691⟩,
  ⟨596,604,3,.geometry,3379673019,6709456⟩,
  ⟨604,611,3,.geometry,3327416969,6262062⟩,
  ⟨611,647,3,.geometry,3197655081,5693461⟩,
  ⟨647,654,3,.geometry,3261807555,5499926⟩,
  ⟨654,662,3,.geometry,3216940445,5136801⟩,
  ⟨662,674,3,.geometry,3424000512,5171018⟩,
  ⟨674,716,3,.geometry,3303544704,4717010⟩,
  ⟨716,728,2,.geometry,3384311307,4579601⟩,
  ⟨728,769,2,.geometry,3323454329,4264756⟩,
  ⟨769,782,2,.geometry,3277877381,3984453⟩,
  ⟨782,795,2,.geometry,3420333610,3939570⟩,
  ⟨795,837,2,.geometry,3317184975,3620729⟩,
  ⟨837,852,2,.geometry,3334008704,3446170⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 53167148922 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,1,.geometry,3342692645,3270777⟩,
  ⟨866,910,1,.geometry,3329852712,3086433⟩,
  ⟨910,924,1,.geometry,3319940479,2914453⟩,
  ⟨924,968,1,.geometry,3431776941,2853169⟩,
  ⟨968,981,1,.geometry,3369838210,2651206⟩,
  ⟨981,1024,1,.geometry,3423264396,2548008⟩,
  ⟨1024,1037,1,.geometry,3318431246,2337977⟩,
  ⟨1037,1051,1,.geometry,3493501152,2326644⟩,
  ⟨1051,1097,1,.geometry,3357369148,2114326⟩,
  ⟨1097,1155,1,.geometry,3345810440,1991912⟩,
  ⟨1155,1182,1,.geometry,3471723106,1951631⟩,
  ⟨1182,1238,0,.geometry,3448636321,1833240⟩,
  ⟨1238,1291,0,.geometry,3475025867,1750795⟩,
  ⟨1291,1345,0,.geometry,3418649232,1631091⟩,
  ⟨1345,1372,0,.geometry,3527892060,1593681⟩,
  ⟨1372,1377,0,.geometry,3454456211,1476335⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 54565191844 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,0,.geometry,3438852646,1391907⟩,
  ⟨1410,1415,0,.geometry,3529173877,1350511⟩,
  ⟨1415,1420,0,.geometry,3448936736,1248812⟩,
  ⟨1420,1425,0,.geometry,3550573153,1215371⟩,
  ⟨1425,1429,0,.geometry,3478957892,1125803⟩,
  ⟨1429,1433,0,.geometry,3482074885,1064545⟩,
  ⟨1433,1439,0,.geometry,3608668822,1041975⟩,
  ⟨1439,1443,0,.geometry,3632874192,990488⟩,
  ⟨1443,1476,0,.geometry,3600302184,926061⟩,
  ⟨1476,1480,0,.geometry,3604215711,874671⟩,
  ⟨1480,1485,20,.geometry,3568754126,819122⟩,
  ⟨1485,1490,20,.geometry,3597410186,782378⟩,
  ⟨1490,1495,20,.geometry,3668747534,754979⟩,
  ⟨1495,1499,20,.geometry,3672329367,715239⟩,
  ⟨1499,1539,20,.geometry,3605621876,664271⟩,
  ⟨1539,1544,20,.geometry,3686267088,642603⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 57189369011 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,20,.geometry,3697035711,609286⟩,
  ⟨1549,1554,20,.geometry,3704520005,577122⟩,
  ⟨1554,1600,20,.geometry,3685574444,542335⟩,
  ⟨1600,1605,20,.geometry,3755187030,522031⟩,
  ⟨1605,1610,20,.geometry,3733111323,490097⟩,
  ⟨1610,1615,20,.geometry,3747044461,464127⟩,
  ⟨1615,1666,20,.geometry,3796814159,443730⟩,
  ⟨1666,1668,20,.geometry,783101409,88272⟩,
  ⟨1668,1671,20,.off,3047422680,0⟩,
  ⟨1671,1676,20,.off,3817183028,0⟩,
  ⟨1676,1729,20,.off,3891742748,0⟩,
  ⟨1729,1734,20,.off,3894662505,0⟩,
  ⟨1734,1739,20,.off,3936908364,0⟩,
  ⟨1739,1795,20,.off,3955946345,0⟩,
  ⟨1795,1800,20,.off,3983133066,0⟩,
  ⟨1800,1856,20,.off,4026717494,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 57459841772 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,4037945757,0⟩,
  ⟨1861,1920,20,.off,4142161396,0⟩,
  ⟨1920,1925,20,.off,4203163995,0⟩,
  ⟨1925,1985,20,.off,4170194708,0⟩,
  ⟨1985,1991,20,.off,4275441183,0⟩,
  ⟨1991,2051,19,.off,4285216093,0⟩,
  ⟨2051,2058,19,.off,4346714404,0⟩,
  ⟨2058,2122,19,.off,4392627591,0⟩,
  ⟨2122,2180,19,.off,4341811305,0⟩,
  ⟨2180,2184,19,.off,4432777366,0⟩,
  ⟨2184,2244,19,.off,4453936014,0⟩,
  ⟨2244,2306,19,.off,4484386496,0⟩,
  ⟨2306,2369,19,.off,4574073134,0⟩,
  ⟨2369,2433,19,.off,4576256036,0⟩,
  ⟨2433,2497,19,.off,4619899165,0⟩,
  ⟨2497,2561,19,.off,4666253441,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 70002858084 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4705296105,0⟩,
  ⟨2625,2689,19,.off,4784908722,0⟩,
  ⟨2689,2754,19,.off,4846272749,0⟩,
  ⟨2754,3527,19,.off,1822773352,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 2635123 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 2635123 16159250928 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 142139417921 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75560441572) (y := 66578976349) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 215732568342 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73593150421) (y := 142139417921) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 117259763219 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59926255604) (y := 57333507615) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 107025078971 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 54044007339) (y := 52981071632) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 224284842190 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 117259763219) (y := 107025078971) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 440017410532 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 215732568342) (y := 224284842190) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 103883810959 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 51774475795) (y := 52109335164) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 107732340766 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 53167148922) (y := 54565191844) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 211616151725 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 103883810959) (y := 107732340766) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 114649210783 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 57189369011) (y := 57459841772) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_2635123 (atoms : Atoms) : Ideal.Paid params 1023986 2635123 86162109012 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 2635123)
    (x := 70002858084) (y := 16159250928) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_2635123 (atoms : Atoms) : Ideal.Paid params 225653 2635123 200811319795 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 2635123)
    (x := 114649210783) (y := 86162109012) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_2635123 atoms)

private theorem M9948_2635123 (atoms : Atoms) : Ideal.Paid params 9948 2635123 412427471520 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 2635123)
    (x := 211616151725) (y := 200811319795) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_2635123 atoms)

private theorem M53_2635123 (atoms : Atoms) : Ideal.Paid params 53 2635123 852444882052 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 2635123)
    (x := 440017410532) (y := 412427471520) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_2635123 atoms)

private theorem budget : ticks 146672645006 ≤ params.sharpMainLo - ticks 852444882052 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 146672645006 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 852444882052) (amount := 146672645006)
    valid logRange (M53_2635123 atoms) budget

end Ideal.G597
