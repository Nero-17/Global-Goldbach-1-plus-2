import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G608 and Blocks.VerifiedGroups.V608. -/
namespace Ideal.G608

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨500000000000000000,520000000000000000,53,3079677⟩
def heads : Array DesignQuote := #[
  ⟨1,4,758441225448061271,253070343007757739,7705086456368154871579915⟩,
  ⟨1,5,1469377694116318264,400860766417799988,7157420997459634059629382⟩,
  ⟨2,5,1891223657562157937,453334669561140831,7025225886688611794675805⟩,
  ⟨2,6,3446374665622627732,712258509675869344,6610935852040140232187363⟩,
  ⟨2,7,5558154979188368919,1045036047331739756,6278087448134530600786392⟩,
  ⟨2,8,8319565380788514299,1457837796887164198,6031509230154166018916815⟩,
  ⟨2,9,11824530192530193760,1955181254175182012,5854324248080621682112733⟩,
  ⟨2,10,16012007339792043484,2532789705513253364,5701091965461019760802212⟩,
  ⟨2,11,21006036433915920238,3196317415964727775,5582840904523567369111557⟩,
  ⟨2,12,26787520965881181582,3944202680193267237,5483496830614022123641051⟩,
  ⟨2,13,33328703939365351258,4775092880989960330,5394953610548498762570071⟩,
  ⟨2,14,40694588188324433818,5691283145497810419,5319388221495501835667562⟩,
  ⟨3,13,55762947708206699259,6960649378822323129,5214636247767737347943905⟩,
  ⟨3,14,68719255566541057699,8392331072444547255,5120874303553304081100143⟩,
  ⟨4,14,121841943440931258925,12917179263528212995,5056818611532730646885515⟩,
  ⟨5,14,213239629483670501021,19843573394931775209,5026351458777527781235792⟩,
  ⟨6,14,368994121646357084874,30358786207785577959,5012755517678438013143401⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9688635399,199280061⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8691747257,163302834⟩,
  ⟨35,66,16,.progression 13,8406088829,153744677⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 11,7646301937,129195128⟩,
  ⟨70,72,15,.progression 11,7210164087,115916884⟩,
  ⟨72,75,15,.progression 10,7012111745,110104597⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,15,.progression 10,6474984440,95073993⟩,
  ⟨79,80,15,.progression 9,6161530217,86784374⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 9,5741896286,76214169⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 8,5266093002,64963502⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73494133418 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 8,10016869131,118561929⟩,
  ⟨85,86,15,.progression 7,9459392495,106695657⟩,
  ⟨86,87,15,.progression 7,4519867824,49074684⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 6,7918316902,77137614⟩,
  ⟨90,91,15,.progression 6,3727680060,34541024⟩,
  ⟨91,92,15,.progression 6,3673331115,33625189⟩,
  ⟨92,93,15,.progression 5,6810743729,58586917⟩,
  ⟨93,94,15,.progression 5,3253993334,26943589⟩,
  ⟨94,95,15,.progression 5,3135014189,25175159⟩,
  ⟨95,96,15,.progression 5,6013772089,46690683⟩,
  ⟨96,97,15,.progression 5,5680260592,42145044⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 4,10494957488,73086902⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75396463339 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 4,2425816400,15847754⟩,
  ⟨129,130,15,.progression 4,6791095341,42040648⟩,
  ⟨130,131,14,.progression 4,6470297100,38615596⟩,
  ⟨131,132,14,.progression 3,2042620315,11674982⟩,
  ⟨132,133,14,.progression 3,3945312792,21931430⟩,
  ⟨133,134,14,.progression 3,5652012894,30304907⟩,
  ⟨134,135,14,.progression 3,3639258306,18995945⟩,
  ⟨135,136,14,.progression 3,1751519533,8882602⟩,
  ⟨136,137,14,.progression 2,6585472602,31839128⟩,
  ⟨137,138,14,.progression 2,1552740577,7155013⟩,
  ⟨138,139,14,.progression 2,4479811016,20006787⟩,
  ⟨139,140,14,.progression 1,4291009315,18523351⟩,
  ⟨140,141,14,.progression 1,4081972457,16930483⟩,
  ⟨141,142,14,.progression 1,3905479411,15648706⟩,
  ⟨142,143,14,.progression 1,3714378094,14326875⟩,
  ⟨143,144,14,.progression 1,4727122667,17619287⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66386262314 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5619039689,20209786⟩,
  ⟨145,146,14,.progression 0,3191902777,10998693⟩,
  ⟨146,147,14,.progression 0,3080178787,10315646⟩,
  ⟨147,148,14,.progression 0,2939110641,9488156⟩,
  ⟨148,149,14,.progression 0,2797562057,8698557⟩,
  ⟨149,150,14,.progression 0,4475559898,13501274⟩,
  ⟨150,151,14,.progression 0,5112861753,14892109⟩,
  ⟨151,152,14,.progression 0,4043077770,11362066⟩,
  ⟨152,153,14,.progression 20,3880875692,10605491⟩,
  ⟨153,154,14,.progression 20,2957343009,7768510⟩,
  ⟨154,155,14,.progression 20,4222976397,10669201⟩,
  ⟨155,156,13,.progression 20,2706144302,6631501⟩,
  ⟨156,157,13,.progression 20,4484268875,10564154⟩,
  ⟨157,158,13,.progression 20,3065277407,7003949⟩,
  ⟨158,159,13,.progression 20,3529413883,7844238⟩,
  ⟨159,160,13,.progression 20,3357686853,7228599⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59631061720 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,13,.progression 20,3733498513,7807528⟩,
  ⟨161,162,13,.progression 20,4573006473,9302925⟩,
  ⟨162,163,13,.progression 20,3869384414,7668676⟩,
  ⟨163,192,13,.progression 20,2777281983,5386782⟩,
  ⟨192,193,13,.progression 20,3526225438,6690784⟩,
  ⟨193,194,13,.progression 20,3370295177,6278735⟩,
  ⟨194,195,13,.progression 19,3648929966,6638944⟩,
  ⟨195,196,13,.progression 19,2304251422,4050576⟩,
  ⟨196,197,13,.progression 19,5114782212,8726623⟩,
  ⟨197,198,13,.progression 19,3135138324,5208120⟩,
  ⟨198,199,13,.progression 19,4329305516,7025004⟩,
  ⟨199,200,13,.progression 19,3165029670,5011938⟩,
  ⟨200,201,13,.progression 19,3032815847,4714043⟩,
  ⟨201,202,13,.progression 19,3181488396,4853930⟩,
  ⟨202,256,13,.progression 19,3041799437,4569438⟩,
  ⟨256,257,13,.progression 19,3962560567,5872214⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56865599615 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2786071094,4085562⟩,
  ⟨258,260,13,.progression 19,3614476004,5248493⟩,
  ⟨260,261,13,.progression 19,3911910994,5643292⟩,
  ⟨261,262,13,.progression 19,2859813263,4109117⟩,
  ⟨262,264,13,.progression 18,2939141996,4144882⟩,
  ⟨264,265,13,.progression 18,4623148119,6411464⟩,
  ⟨265,266,13,.progression 18,2875450679,3924601⟩,
  ⟨266,267,13,.progression 18,3299003444,4445350⟩,
  ⟨267,269,13,.progression 18,2626123815,3501029⟩,
  ⟨269,270,13,.progression 18,3527888341,4668011⟩,
  ⟨270,271,13,.progression 18,3525942049,4637249⟩,
  ⟨271,273,13,.progression 18,3383236640,4435883⟩,
  ⟨273,274,12,.progression 18,3523598351,4616949⟩,
  ⟨274,275,12,.progression 18,3228910772,4241364⟩,
  ⟨275,277,11,.progression 18,3224993993,4259221⟩,
  ⟨277,278,11,.progression 18,3207143038,4271547⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 53229496606 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,11,.progression 18,3189826802,4293386⟩,
  ⟨279,281,11,.progression 18,3511303421,4790730⟩,
  ⟨281,282,10,.progression 18,2914777682,4036733⟩,
  ⟨282,283,10,.progression 18,3424947192,4831576⟩,
  ⟨283,284,10,.progression 18,3175768429,4568266⟩,
  ⟨284,286,10,.progression 18,3239348794,4758051⟩,
  ⟨286,287,10,.progression 18,3560760222,5361228⟩,
  ⟨287,288,9,.progression 18,3041495941,4704257⟩,
  ⟨288,290,9,.progression 18,3424228564,5443239⟩,
  ⟨290,291,9,.progression 18,2703753788,4423913⟩,
  ⟨291,320,9,.progression 18,3604418793,6082794⟩,
  ⟨320,322,8,.progression 18,2994016325,5223646⟩,
  ⟨322,323,8,.progression 18,3010262435,5428404⟩,
  ⟨323,325,8,.progression 18,3562147406,6657202⟩,
  ⟨325,326,8,.progression 18,3461902020,6726361⟩,
  ⟨326,327,8,.progression 18,3249436423,6553472⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 52152277495 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,8,.progression 18,3050482124,6389487⟩,
  ⟨328,330,7,.progression 18,3092191816,6731762⟩,
  ⟨330,331,7,.progression 18,3118085499,7075610⟩,
  ⟨331,332,7,.progression 18,3031344984,7175162⟩,
  ⟨332,334,7,.progression 18,3451078174,8513956⟩,
  ⟨334,335,7,.progression 18,3206061884,8251134⟩,
  ⟨335,336,7,.progression 18,3112574049,8363069⟩,
  ⟨336,340,7,.progression 18,3020485303,8479442⟩,
  ⟨340,341,7,.progression 18,3438288780,10074449⟩,
  ⟨341,345,6,.progression 18,3290911422,10076473⟩,
  ⟨345,349,6,.progression 18,2952920141,9468080⟩,
  ⟨349,352,6,.progression 18,3194107862,10708264⟩,
  ⟨352,384,6,.progression 18,3233963143,11338652⟩,
  ⟨384,389,6,.progression 18,2953888729,10864559⟩,
  ⟨389,394,6,.progression 18,3250888354,12492784⟩,
  ⟨394,398,5,.progression 17,3291290624,13238088⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 50837803859 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,5,.progression 17,3294429121,13858872⟩,
  ⟨402,407,5,.progression 17,3232903270,14238515⟩,
  ⟨407,411,5,.progression 17,2989207423,13756068⟩,
  ⟨411,418,5,.progression 17,3192649366,15387542⟩,
  ⟨418,452,5,.geometry,3034118992,14056727⟩,
  ⟨452,458,5,.geometry,3350783697,14700670⟩,
  ⟨458,463,5,.geometry,3026520055,12576116⟩,
  ⟨463,470,5,.geometry,3094050785,12183271⟩,
  ⟨470,475,5,.geometry,3479538480,12963429⟩,
  ⟨475,482,5,.geometry,3135282415,11057530⟩,
  ⟨482,516,4,.geometry,3188571395,10652274⟩,
  ⟨516,522,4,.geometry,3107338880,9848835⟩,
  ⟨522,528,4,.geometry,3131487733,9411613⟩,
  ⟨528,533,4,.geometry,3444718627,9801498⟩,
  ⟨533,540,4,.geometry,3027224915,8159588⟩,
  ⟨540,546,4,.geometry,3098917918,7915325⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 51018310945 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3246280923,7850434⟩,
  ⟨581,589,4,.geometry,3250834574,7441818⟩,
  ⟨589,596,4,.geometry,3182516093,6892902⟩,
  ⟨596,604,4,.geometry,3308535792,6778502⟩,
  ⟨604,611,3,.geometry,3258711410,6326504⟩,
  ⟨611,647,3,.geometry,3128473553,5752051⟩,
  ⟨647,654,3,.geometry,3187963540,5556525⟩,
  ⟨654,662,3,.geometry,3140771928,5189663⟩,
  ⟨662,674,3,.geometry,3339167569,5224232⟩,
  ⟨674,716,3,.geometry,3217923466,4765552⟩,
  ⟨716,728,3,.geometry,3301545400,4626729⟩,
  ⟨728,769,3,.geometry,3247629608,4308644⟩,
  ⟨769,782,3,.geometry,3208791408,4025456⟩,
  ⟨782,795,3,.geometry,3354380778,3980111⟩,
  ⟨795,837,2,.geometry,3250858625,3657989⟩,
  ⟨837,852,2,.geometry,3264189816,3481634⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 51974433229 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,2,.geometry,3270164073,3304436⟩,
  ⟨866,910,2,.geometry,3257054789,3118195⟩,
  ⟨910,924,2,.geometry,3246789218,2944445⟩,
  ⟨924,968,2,.geometry,3355548958,2882530⟩,
  ⟨968,981,1,.geometry,3293704448,2678489⟩,
  ⟨981,1024,1,.geometry,3342303447,2574229⟩,
  ⟨1024,1037,1,.geometry,3236355259,2362037⟩,
  ⟨1037,1051,1,.geometry,3403090060,2350587⟩,
  ⟨1051,1097,1,.geometry,3266531082,2136084⟩,
  ⟨1097,1155,1,.geometry,3251207688,2012410⟩,
  ⟨1155,1182,1,.geometry,3369108565,1971715⟩,
  ⟨1182,1238,1,.geometry,3346014627,1852106⟩,
  ⟨1238,1291,1,.geometry,3378360645,1768812⟩,
  ⟨1291,1345,1,.geometry,3330532054,1647876⟩,
  ⟨1345,1372,1,.geometry,3444446783,1610081⟩,
  ⟨1372,1377,0,.geometry,3376759450,1491527⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 53204676705 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,0,.geometry,3357951934,1406231⟩,
  ⟨1410,1415,0,.geometry,3442254265,1364409⟩,
  ⟨1415,1420,0,.geometry,3360119316,1261663⟩,
  ⟨1420,1425,0,.geometry,3454955241,1227878⟩,
  ⟨1425,1429,0,.geometry,3381041856,1137388⟩,
  ⟨1429,1433,0,.geometry,3379659619,1075500⟩,
  ⟨1433,1439,0,.geometry,3497798114,1052697⟩,
  ⟨1439,1443,0,.geometry,3516340499,1000680⟩,
  ⟨1443,1476,0,.geometry,3479724679,935590⟩,
  ⟨1476,1480,0,.geometry,3478282924,883672⟩,
  ⟨1480,1485,0,.geometry,3449756003,827552⟩,
  ⟨1485,1490,0,.geometry,3487437927,790429⟩,
  ⟨1490,1495,0,.geometry,3567403183,762749⟩,
  ⟨1495,1499,0,.geometry,3582031137,722599⟩,
  ⟨1499,1539,20,.geometry,3517488214,671107⟩,
  ⟨1539,1544,20,.geometry,3592040637,649216⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 55560054908 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,20,.geometry,3598199155,615556⟩,
  ⟨1549,1554,20,.geometry,3600994325,583060⟩,
  ⟨1554,1600,20,.geometry,3577910444,547916⟩,
  ⟨1600,1605,20,.geometry,3640606471,527403⟩,
  ⟨1605,1610,20,.geometry,3614178926,495141⟩,
  ⟨1610,1615,20,.geometry,3622397253,468902⟩,
  ⟨1615,1666,20,.geometry,3665029576,448296⟩,
  ⟨1666,1671,20,.geometry,3692434646,426598⟩,
  ⟨1671,1676,20,.geometry,3673095205,400630⟩,
  ⟨1676,1729,20,.geometry,3738668349,384929⟩,
  ⟨1729,1730,20,.geometry,164127593,16377⟩,
  ⟨1730,1734,20,.off,3570805271,0⟩,
  ⟨1734,1739,20,.off,3768960454,0⟩,
  ⟨1739,1795,20,.off,3780334472,0⟩,
  ⟨1795,1800,20,.off,3799210165,0⟩,
  ⟨1800,1856,20,.off,3833391637,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 55345258750 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3836543725,0⟩,
  ⟨1861,1920,20,.off,3927610921,0⟩,
  ⟨1920,1925,20,.off,3977157473,0⟩,
  ⟨1925,1985,20,.off,3937615873,0⟩,
  ⟨1985,1991,20,.off,4028229049,0⟩,
  ⟨1991,2051,20,.off,4041196573,0⟩,
  ⟨2051,2058,20,.off,4119617920,0⟩,
  ⟨2058,2122,20,.off,4184478198,0⟩,
  ⟨2122,2180,20,.off,4157755266,0⟩,
  ⟨2180,2184,19,.off,4255204342,0⟩,
  ⟨2184,2244,19,.off,4268115720,0⟩,
  ⟨2244,2306,19,.off,4289627894,0⟩,
  ⟨2306,2369,19,.off,4367392442,0⟩,
  ⟨2369,2433,19,.off,4361200475,0⟩,
  ⟨2433,2497,19,.off,4394250325,0⟩,
  ⟨2497,2561,19,.off,4429493955,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 66575490151 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4457427072,0⟩,
  ⟨2625,2689,19,.off,4523309712,0⟩,
  ⟨2689,2754,19,.off,4571454849,0⟩,
  ⟨2754,2819,19,.off,4618824808,0⟩,
  ⟨2819,2884,19,.off,4673908232,0⟩,
  ⟨2884,3009,19,.off,4691452985,0⟩,
  ⟨3009,3528,19,.off,2702643598,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 3079677 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 3079677 30239021256 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141782725653 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75396463339) (y := 66386262314) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 215276859071 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73494133418) (y := 141782725653) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 116496661335 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59631061720) (y := 56865599615) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 105381774101 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 53229496606) (y := 52152277495) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 221878435436 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 116496661335) (y := 105381774101) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 437155294507 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 215276859071) (y := 221878435436) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 101856114804 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 50837803859) (y := 51018310945) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 105179109934 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 51974433229) (y := 53204676705) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 207035224738 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 101856114804) (y := 105179109934) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 110905313658 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 55560054908) (y := 55345258750) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_3079677 (atoms : Atoms) : Ideal.Paid params 1023986 3079677 96814511407 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 3079677)
    (x := 66575490151) (y := 30239021256) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_3079677 (atoms : Atoms) : Ideal.Paid params 225653 3079677 207719825065 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 3079677)
    (x := 110905313658) (y := 96814511407) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_3079677 atoms)

private theorem M9948_3079677 (atoms : Atoms) : Ideal.Paid params 9948 3079677 414755049803 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 3079677)
    (x := 207035224738) (y := 207719825065) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_3079677 atoms)

private theorem M53_3079677 (atoms : Atoms) : Ideal.Paid params 53 3079677 851910344310 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 3079677)
    (x := 437155294507) (y := 414755049803) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_3079677 atoms)

private theorem budget : ticks 147372726401 ≤ params.sharpMainLo - ticks 851910344310 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 147372726401 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 851910344310) (amount := 147372726401)
    valid logRange (M53_3079677 atoms) budget

end Ideal.G608
