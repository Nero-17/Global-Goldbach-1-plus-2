import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G557 and Blocks.VerifiedGroups.V557. -/
namespace Ideal.G557

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨60000000000000000,62880000000000000,43,1337341⟩
def heads : Array DesignQuote := #[
  ⟨1,4,2090839238671646574,697653664083449672,7358118320379202922513714⟩,
  ⟨1,5,4050719301350457101,1105076079460267394,6835114812313034087335043⟩,
  ⟨2,5,5213646586922777369,1249733925818777955,6708872586228096782291916⟩,
  ⟨2,6,9500822070939273251,1963524264219118441,6313238466979766478094258⟩,
  ⟨2,7,15322490099460991655,2880911365809166434,5995378576301620763610669⟩,
  ⟨2,8,22935031388846087515,4018905844714077629,5759904034464619199496134⟩,
  ⟨2,9,32597372632177184639,5389961343201626561,5590697878235979321366089⟩,
  ⟨2,10,44141235662671026852,6982287997096506543,5444365806246708997139150⟩,
  ⟨2,11,57908567741089000387,8811473246207987956,5331439714785526867786449⟩,
  ⟨2,12,73846724478442194602,10873211847032759587,5236569208867870306996327⟩,
  ⟨3,12,122146875453806076055,15632807309534437398,5082483704858970114104741⟩,
  ⟨4,12,209752933709797291239,23236978521452689959,5035360536098374766937431⟩,
  ⟨5,12,351917979413991043590,34183693536810146439,5014491038806957877593933⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨23,24,12,.progression 10,11987007225,305256448⟩,
  ⟨24,25,13,.geometry,0,0⟩,
  ⟨25,27,12,.progression 9,10949135166,257876352⟩,
  ⟨27,28,13,.geometry,0,0⟩,
  ⟨28,29,13,.geometry,0,0⟩,
  ⟨29,31,12,.progression 9,9691755334,205942152⟩,
  ⟨31,32,13,.geometry,0,0⟩,
  ⟨32,33,13,.geometry,0,0⟩,
  ⟨33,35,12,.progression 8,8694564707,168713929⟩,
  ⟨35,66,12,.progression 8,8408821148,158763263⟩,
  ⟨66,67,13,.geometry,0,0⟩,
  ⟨67,70,12,.progression 7,7648808756,133445533⟩,
  ⟨70,72,12,.progression 7,7213114017,119868981⟩,
  ⟨72,75,12,.progression 7,7015571885,114007501⟩,
  ⟨75,76,13,.geometry,0,0⟩,
  ⟨76,79,12,.progression 6,6479830635,98712968⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 81 43 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 43 81 79651196000 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨79,80,12,.progression 6,6167190198,90211907⟩,
  ⟨80,81,13,.geometry,0,0⟩,
  ⟨81,82,12,.progression 5,5748652484,79424819⟩,
  ⟨82,83,13,.geometry,0,0⟩,
  ⟨83,84,12,.progression 5,5274100233,67806681⟩,
  ⟨84,85,12,.progression 5,10034249170,123902586⟩,
  ⟨85,86,12,.progression 5,9478256675,111869690⟩,
  ⟨86,87,11,.progression 5,4529155662,51631051⟩,
  ⟨87,88,13,.geometry,0,0⟩,
  ⟨88,89,13,.geometry,0,0⟩,
  ⟨89,90,11,.progression 4,7934974448,81340239⟩,
  ⟨90,91,11,.progression 4,3735614576,36555987⟩,
  ⟨91,92,11,.progression 4,3681173554,35620755⟩,
  ⟨92,93,11,.progression 3,6825519924,62356154⟩,
  ⟨93,94,11,.progression 3,3261125820,28722489⟩,
  ⟨94,95,11,.progression 3,3141946378,26874784⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 166 81 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 81 166 70608276264 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨95,96,11,.progression 3,6027206204,49926458⟩,
  ⟨96,97,11,.progression 3,5693136078,45178609⟩,
  ⟨97,98,13,.geometry,0,0⟩,
  ⟨98,99,11,.progression 2,10519267348,78371157⟩,
  ⟨99,128,13,.geometry,0,0⟩,
  ⟨128,129,11,.progression 2,2431566326,17004620⟩,
  ⟨129,130,11,.progression 1,6807544856,45064468⟩,
  ⟨130,131,11,.progression 1,6486326055,41334559⟩,
  ⟨131,132,11,.progression 1,2048505302,12526241⟩,
  ⟨132,133,11,.progression 1,3957751171,23591086⟩,
  ⟨133,134,11,.progression 1,5671945798,32716828⟩,
  ⟨134,135,11,.progression 1,3653167368,20568162⟩,
  ⟨135,136,11,.progression 0,1758803668,9604159⟩,
  ⟨136,137,11,.progression 0,6616656933,34414036⟩,
  ⟨137,138,11,.progression 0,1560996035,7763257⟩,
  ⟨138,139,11,.progression 0,4505459350,21767740⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 353 166 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 166 353 68178163872 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨139,140,10,.progression 0,4317359754,20223780⟩,
  ⟨140,141,10,.progression 0,4107302672,18594968⟩,
  ⟨141,142,10,.progression 0,3929949968,17284977⟩,
  ⟨142,143,10,.progression 16,3737919677,15849054⟩,
  ⟨143,144,10,.progression 16,4757418293,19448685⟩,
  ⟨144,145,10,.progression 16,5655506526,22251468⟩,
  ⟨145,146,10,.progression 16,3212916383,12142042⟩,
  ⟨146,147,10,.progression 16,3100654662,11425800⟩,
  ⟨147,148,10,.progression 16,2958908934,10558420⟩,
  ⟨148,149,10,.progression 16,2816682413,9731177⟩,
  ⟨149,150,10,.progression 16,4506533880,15175347⟩,
  ⟨150,151,10,.progression 16,5148802803,16840064⟩,
  ⟨151,152,10,.progression 16,4071995841,12937381⟩,
  ⟨152,153,10,.progression 16,3909026745,12159977⟩,
  ⟨153,154,10,.progression 16,2979169387,9055152⟩,
  ⟨154,155,10,.progression 16,4254715926,12659899⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 759 353 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 353 759 63701202055 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨155,156,10,.progression 15,2726835305,7970297⟩,
  ⟨156,157,10,.progression 15,4522649604,12761036⟩,
  ⟨157,158,10,.progression 15,3093890132,8497477⟩,
  ⟨158,159,10,.progression 15,3565051893,9558519⟩,
  ⟨159,160,10,.progression 15,3394837199,8857683⟩,
  ⟨160,161,10,.progression 15,3778471758,9622028⟩,
  ⟨161,162,10,.progression 15,4632861225,11535339⟩,
  ⟨162,163,10,.progression 15,3924351809,9571549⟩,
  ⟨163,192,10,.progression 15,2819641946,6764829⟩,
  ⟨192,193,10,.progression 15,3584326959,8462566⟩,
  ⟨193,194,10,.progression 15,3429839779,7996059⟩,
  ⟨194,195,10,.progression 15,3717248746,8587627⟩,
  ⟨195,196,10,.progression 15,2351006772,5377517⟩,
  ⟨196,197,10,.progression 15,5226372608,11878937⟩,
  ⟨197,198,10,.progression 14,3208348300,7230726⟩,
  ⟨198,199,10,.progression 14,4436993773,9816673⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1643 759 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 759 1643 58557216670 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨199,200,10,.progression 14,3249494649,7057658⟩,
  ⟨200,201,10,.progression 14,3118599540,6682882⟩,
  ⟨201,202,9,.progression 14,3276260148,6934604⟩,
  ⟨202,256,9,.progression 14,3133534677,6577632⟩,
  ⟨256,257,9,.progression 14,4083632731,8519926⟩,
  ⟨257,258,9,.progression 14,2872263129,5971858⟩,
  ⟨258,260,9,.progression 14,3728019602,7740555⟩,
  ⟨260,261,9,.progression 14,4036616993,8392726⟩,
  ⟨261,262,9,.progression 14,2952345845,6161565⟩,
  ⟨262,264,9,.progression 14,3035775618,6376789⟩,
  ⟨264,265,9,.progression 14,4777508698,10119268⟩,
  ⟨265,266,9,.progression 14,2973141846,6370846⟩,
  ⟨266,267,8,.progression 14,3411177688,7411622⟩,
  ⟨267,269,8,.progression 14,2714548373,5998189⟩,
  ⟨269,270,8,.progression 14,3645575967,8194966⟩,
  ⟨270,271,8,.progression 14,3642254467,8368043⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3577 1643 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1643 3577 54767629100 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨271,273,8,.progression 14,3493688582,8197345⟩,
  ⟨273,274,8,.progression 14,3638252140,8756777⟩,
  ⟨274,275,7,.progression 14,3333336558,8241185⟩,
  ⟨275,277,7,.progression 14,3329934995,8464874⟩,
  ⟨277,278,7,.progression 14,3313024811,8686792⟩,
  ⟨278,279,7,.progression 14,3296668399,8919001⟩,
  ⟨279,281,7,.progression 14,3630783000,10168374⟩,
  ⟨281,282,7,.progression 14,3016867096,8728591⟩,
  ⟨282,283,7,.progression 14,3549453863,10646779⟩,
  ⟨283,284,7,.progression 14,3295400444,10238456⟩,
  ⟨284,286,6,.progression 14,3363142385,10831768⟩,
  ⟨286,287,6,.progression 14,3697249294,12402022⟩,
  ⟨287,288,6,.progression 14,3159840062,11044983⟩,
  ⟨288,290,6,.progression 14,3560706841,12948017⟩,
  ⟨290,291,6,.progression 14,2814193444,10652213⟩,
  ⟨291,320,6,.progression 14,3755456356,14816634⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7797 3577 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3577 7797 54411742081 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨320,322,5,.progression 14,3119946342,12864356⟩,
  ⟨322,323,5,.progression 14,3138398134,13496017⟩,
  ⟨323,325,5,.progression 14,3715747200,16703397⟩,
  ⟨325,326,5,.progression 14,3613301530,17027467⟩,
  ⟨326,327,5,.progression 14,3393493896,16716449⟩,
  ⟨327,328,5,.progression 14,3187617773,16411455⟩,
  ⟨328,330,5,.progression 14,3233724365,17400405⟩,
  ⟨330,331,5,.progression 14,3266387699,18399048⟩,
  ⟨331,332,5,.progression 14,3181209394,18760246⟩,
  ⟨332,334,5,.progression 13,3628247764,22328168⟩,
  ⟨334,335,4,.progression 13,3375195752,21683202⟩,
  ⟨335,336,4,.progression 13,3277008710,22019054⟩,
  ⟨336,340,4,.progression 13,3180295827,22364710⟩,
  ⟨340,341,4,.progression 13,3620485220,26613174⟩,
  ⟨341,345,4,.geometry,3466202129,24768518⟩,
  ⟨345,349,4,.geometry,3114549325,21062140⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 17007 7797 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7797 17007 53820428866 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨349,352,4,.geometry,3373664384,21629270⟩,
  ⟨352,384,4,.geometry,3420763430,20784274⟩,
  ⟨384,389,4,.geometry,3129601732,17951498⟩,
  ⟨389,394,4,.geometry,3449615386,18766953⟩,
  ⟨394,398,4,.geometry,3499645961,17976757⟩,
  ⟨398,402,3,.geometry,3506246146,17072134⟩,
  ⟨402,407,3,.geometry,3443647407,15877652⟩,
  ⟨407,411,3,.geometry,3186720018,13945821⟩,
  ⟨411,418,3,.geometry,3406713142,14110011⟩,
  ⟨418,452,3,.geometry,3240509776,12728538⟩,
  ⟨452,458,3,.geometry,3582262407,13311637⟩,
  ⟨458,463,3,.geometry,3238916898,11387827⟩,
  ⟨463,470,3,.geometry,3314675353,11032101⟩,
  ⟨470,475,3,.geometry,3731837897,11738544⟩,
  ⟨475,482,2,.geometry,3362167272,10012729⟩,
  ⟨482,516,2,.geometry,3418622617,9645765⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 37114 17007 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 17007 37114 54543581337 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨516,522,2,.geometry,3332126548,8918241⟩,
  ⟨522,528,2,.geometry,3358657178,8522331⟩,
  ⟨528,533,2,.geometry,3695361955,8875377⟩,
  ⟨533,540,2,.geometry,3248171926,7388607⟩,
  ⟨540,546,2,.geometry,3325819710,7167424⟩,
  ⟨546,581,1,.geometry,3482067742,7108665⟩,
  ⟨581,589,1,.geometry,3484635221,6738658⟩,
  ⟨589,596,1,.geometry,3409039792,6241608⟩,
  ⟨596,604,1,.geometry,3541486775,6138017⟩,
  ⟨604,611,1,.geometry,3488995940,5728728⟩,
  ⟨611,647,1,.geometry,3355278933,5208553⟩,
  ⟨647,654,1,.geometry,3425033464,5031502⟩,
  ⟨654,662,1,.geometry,3380414886,4699304⟩,
  ⟨662,674,1,.geometry,3600811270,4730607⟩,
  ⟨674,716,1,.geometry,3476963444,4315266⟩,
  ⟨716,728,1,.geometry,3574691287,4189560⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 81003 37114 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 37114 81003 55280558519 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨728,769,0,.geometry,3514211770,3901531⟩,
  ⟨769,782,0,.geometry,3467707741,3645101⟩,
  ⟨782,795,0,.geometry,3620237726,3604040⟩,
  ⟨795,837,0,.geometry,3512896194,3312355⟩,
  ⟨837,852,0,.geometry,3532654436,3152663⟩,
  ⟨852,866,0,.geometry,3544753659,2992208⟩,
  ⟨866,910,0,.geometry,3536366096,2823565⟩,
  ⟨910,924,0,.geometry,3531266577,2666232⟩,
  ⟨924,968,0,.geometry,3656041180,2610168⟩,
  ⟨968,981,0,.geometry,3596064391,2425406⟩,
  ⟨981,1024,0,.geometry,3659424861,2330997⟩,
  ⟨1024,1037,0,.geometry,3553665747,2138855⟩,
  ⟨1037,1051,0,.geometry,3748176680,2128486⟩,
  ⟨1051,1097,0,.geometry,3609059053,1934252⟩,
  ⟨1097,1155,16,.geometry,3600543616,1822263⟩,
  ⟨1155,1182,16,.geometry,3727097442,1785414⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 176807 81003 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 81003 176807 57453440705 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1182,1238,16,.geometry,3697461890,1677106⟩,
  ⟨1238,1291,16,.geometry,3728957886,1601682⟩,
  ⟨1291,1345,16,.geometry,3671782801,1492174⟩,
  ⟨1345,1372,16,.geometry,3792683504,1457950⟩,
  ⟨1372,1377,16,.geometry,3717412505,1350598⟩,
  ⟨1377,1410,16,.geometry,3704338547,1273361⟩,
  ⟨1410,1415,16,.geometry,3805709970,1235491⟩,
  ⟨1415,1420,16,.geometry,3723247069,1142454⟩,
  ⟨1420,1425,16,.geometry,3837358248,1111861⟩,
  ⟨1425,1429,16,.geometry,3764401102,1029921⟩,
  ⟨1429,1433,16,.geometry,3772416557,973881⟩,
  ⟨1433,1439,16,.geometry,3914552580,953233⟩,
  ⟨1439,1443,16,.geometry,3946000130,906131⟩,
  ⟨1443,1476,16,.geometry,3915996698,847191⟩,
  ⟨1476,1480,16,.geometry,3925779780,800179⟩,
  ⟨1480,1485,16,.geometry,3905382259,749361⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 385936 176807 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 176807 385936 60842084100 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1485,1488,16,.geometry,2462584183,449887⟩,
  ⟨1488,1490,16,.off,1496730692,0⟩,
  ⟨1490,1495,16,.off,4064115864,0⟩,
  ⟨1495,1499,16,.off,4094286637,0⟩,
  ⟨1499,1539,16,.off,4046783675,0⟩,
  ⟨1539,1544,16,.off,4165519909,0⟩,
  ⟨1544,1549,16,.off,4207372951,0⟩,
  ⟨1549,1554,16,.off,4246630666,0⟩,
  ⟨1554,1600,16,.off,4256876871,0⟩,
  ⟨1600,1605,16,.off,4370718345,0⟩,
  ⟨1605,1610,15,.off,4349627385,0⟩,
  ⟨1610,1615,15,.off,4369214680,0⟩,
  ⟨1615,1666,15,.off,4430743922,0⟩,
  ⟨1666,1671,15,.off,4474447183,0⟩,
  ⟨1671,1676,15,.off,4461935221,0⟩,
  ⟨1676,1729,15,.off,4553053018,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 802322 385936 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 385936 802322 64051091089 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1729,1734,15,.off,4560575684,0⟩,
  ⟨1734,1739,15,.off,4614336295,0⟩,
  ⟨1739,1795,15,.off,4641083102,0⟩,
  ⟨1795,1800,15,.off,4677585748,0⟩,
  ⟨1800,1856,15,.off,4733573885,0⟩,
  ⟨1856,1861,15,.off,4751685418,0⟩,
  ⟨1861,1920,15,.off,4879516433,0⟩,
  ⟨1920,1925,15,.off,4956812134,0⟩,
  ⟨1925,1985,15,.off,4923410824,0⟩,
  ⟨1985,1991,15,.off,5053435559,0⟩,
  ⟨1991,3523,15,.off,2386610809,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1337341 802322 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 802322 1337341 50178625891 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M81_353 (atoms : Atoms) : Ideal.Paid params 81 353 138786440136 [] :=
  Ideal.Paid.append (o := params) (a := 81) (b := 166) (c := 353)
    (x := 70608276264) (y := 68178163872) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M43_353 (atoms : Atoms) : Ideal.Paid params 43 353 218437636136 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 81) (c := 353)
    (x := 79651196000) (y := 138786440136) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M81_353 atoms)

private theorem M353_1643 (atoms : Atoms) : Ideal.Paid params 353 1643 122258418725 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 759) (c := 1643)
    (x := 63701202055) (y := 58557216670) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1643_7797 (atoms : Atoms) : Ideal.Paid params 1643 7797 109179371181 [] :=
  Ideal.Paid.append (o := params) (a := 1643) (b := 3577) (c := 7797)
    (x := 54767629100) (y := 54411742081) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M353_7797 (atoms : Atoms) : Ideal.Paid params 353 7797 231437789906 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 1643) (c := 7797)
    (x := 122258418725) (y := 109179371181) (xs := []) (ys := [])
    (by decide) (by decide) (M353_1643 atoms) (M1643_7797 atoms)

private theorem M43_7797 (atoms : Atoms) : Ideal.Paid params 43 7797 449875426042 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 353) (c := 7797)
    (x := 218437636136) (y := 231437789906) (xs := []) (ys := [])
    (by decide) (by decide) (M43_353 atoms) (M353_7797 atoms)

private theorem M17007_81003 (atoms : Atoms) : Ideal.Paid params 17007 81003 109824139856 [] :=
  Ideal.Paid.append (o := params) (a := 17007) (b := 37114) (c := 81003)
    (x := 54543581337) (y := 55280558519) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7797_81003 (atoms : Atoms) : Ideal.Paid params 7797 81003 163644568722 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 17007) (c := 81003)
    (x := 53820428866) (y := 109824139856) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M17007_81003 atoms)

private theorem M81003_385936 (atoms : Atoms) : Ideal.Paid params 81003 385936 118295524805 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 176807) (c := 385936)
    (x := 57453440705) (y := 60842084100) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M385936_1337341 (atoms : Atoms) : Ideal.Paid params 385936 1337341 114229716980 [] :=
  Ideal.Paid.append (o := params) (a := 385936) (b := 802322) (c := 1337341)
    (x := 64051091089) (y := 50178625891) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M81003_1337341 (atoms : Atoms) : Ideal.Paid params 81003 1337341 232525241785 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 385936) (c := 1337341)
    (x := 118295524805) (y := 114229716980) (xs := []) (ys := [])
    (by decide) (by decide) (M81003_385936 atoms) (M385936_1337341 atoms)

private theorem M7797_1337341 (atoms : Atoms) : Ideal.Paid params 7797 1337341 396169810507 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 81003) (c := 1337341)
    (x := 163644568722) (y := 232525241785) (xs := []) (ys := [])
    (by decide) (by decide) (M7797_81003 atoms) (M81003_1337341 atoms)

private theorem M43_1337341 (atoms : Atoms) : Ideal.Paid params 43 1337341 846045236549 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 7797) (c := 1337341)
    (x := 449875426042) (y := 396169810507) (xs := []) (ys := [])
    (by decide) (by decide) (M43_7797 atoms) (M7797_1337341 atoms)

private theorem budget : ticks 153535363538 ≤ params.sharpMainLo - ticks 846045236549 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 153535363538 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 846045236549) (amount := 153535363538)
    valid logRange (M43_1337341 atoms) budget

end Ideal.G557
