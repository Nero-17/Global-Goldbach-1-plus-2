import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G539 and Blocks.VerifiedGroups.V539. -/
namespace Ideal.G539

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨27168255187934481,28472331436955336,41,845623⟩
def heads : Array DesignQuote := #[
  ⟨1,4,3029493814879023983,1010855892030640156,7174165393511725463862300⟩,
  ⟨1,5,5869236027643000946,1601185120316250221,6664236970933686153930911⟩,
  ⟨2,5,7554243977561363400,1810785160921028626,6541150799966573217050921⟩,
  ⟨2,6,13766089930125729195,2845022070139385360,6155407532024996066650236⟩,
  ⟨2,7,22201318542828848513,4174257770683612966,5845494137268515279148832⟩,
  ⟨2,8,33231409284571099695,5823139563070743428,5615906457980832219935993⟩,
  ⟨2,9,47231530584756843446,7809711984743521260,5450930454941771640460597⟩,
  ⟨2,10,63957858113272994791,10116892270597420077,5308256684132907104024241⟩,
  ⟨2,11,83905851841126897304,12767265631868410959,5198153744480313771532991⟩,
  ⟨3,11,136799051823608839979,18050141201113608512,5065473430221431913852776⟩,
  ⟨4,11,229656322248069320917,26204103268072959152,5026326696276550386524431⟩,
  ⟨5,11,373674813534949606368,37404092176790770863,5009841346548179282032847⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨21,22,11,.progression 8,12575513870,334715082⟩,
  ⟨22,24,11,.progression 8,11979295648,305707900⟩,
  ⟨24,25,12,.geometry,0,0⟩,
  ⟨25,27,11,.progression 8,10942415843,258548128⟩,
  ⟨27,28,12,.geometry,0,0⟩,
  ⟨28,29,12,.geometry,0,0⟩,
  ⟨29,31,11,.progression 7,9686243363,206959593⟩,
  ⟨31,32,12,.geometry,0,0⟩,
  ⟨32,33,12,.geometry,0,0⟩,
  ⟨33,35,11,.progression 7,8690014215,169696828⟩,
  ⟨35,66,11,.progression 7,8404547354,159798742⟩,
  ⟨66,67,12,.geometry,0,0⟩,
  ⟨67,70,11,.progression 6,7645271702,134593737⟩,
  ⟨70,72,11,.progression 6,7210000457,121010482⟩,
  ⟨72,75,11,.progression 6,7012651188,115146643⟩,
  ⟨75,76,12,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 78 41 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 41 78 85952130775 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨76,79,11,.progression 5,6477433519,99561823⟩,
  ⟨79,80,11,.progression 5,6165099738,91026560⟩,
  ⟨80,81,12,.geometry,0,0⟩,
  ⟨81,82,10,.progression 5,5746333492,80226710⟩,
  ⟨82,83,12,.geometry,0,0⟩,
  ⟨83,84,10,.progression 4,5270589277,68793869⟩,
  ⟨84,85,10,.progression 4,10025930364,125704900⟩,
  ⟨85,86,10,.progression 4,9468531055,113495414⟩,
  ⟨86,87,10,.progression 4,4524467870,52380840⟩,
  ⟨87,88,12,.geometry,0,0⟩,
  ⟨88,89,12,.geometry,0,0⟩,
  ⟨89,90,10,.progression 3,7927696539,82899887⟩,
  ⟨90,91,10,.progression 3,3732410113,37224623⟩,
  ⟨91,92,10,.progression 3,3678071543,36264085⟩,
  ⟨92,93,10,.progression 3,6820325502,63556755⟩,
  ⟨93,94,10,.progression 2,3258814735,29305012⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 159 78 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 78 159 73976144225 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨94,95,10,.progression 2,3139860720,27388903⟩,
  ⟨95,96,10,.progression 2,6023521428,50812865⟩,
  ⟨96,97,10,.progression 1,5690085729,45881743⟩,
  ⟨97,98,12,.geometry,0,0⟩,
  ⟨98,99,10,.progression 1,10514820959,79639651⟩,
  ⟨99,128,12,.geometry,0,0⟩,
  ⟨128,129,10,.progression 1,2430834789,17344719⟩,
  ⟨129,130,10,.progression 1,6806288274,46213898⟩,
  ⟨130,131,10,.progression 0,6485690672,42530082⟩,
  ⟨131,132,10,.progression 0,2048514037,12861003⟩,
  ⟨132,133,10,.progression 0,3958040129,24186001⟩,
  ⟨133,134,10,.progression 0,5672896663,33472587⟩,
  ⟨134,135,10,.progression 0,3654052650,21008234⟩,
  ⟨135,136,9,.progression 0,1758885718,9838162⟩,
  ⟨136,137,9,.progression 0,6614347030,35466785⟩,
  ⟨137,138,9,.progression 0,1559829520,8051385⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 337 159 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 159 337 66812364336 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨138,139,9,.progression 15,4500834018,22570880⟩,
  ⟨139,140,9,.progression 15,4311776987,20906518⟩,
  ⟨140,141,9,.progression 15,4102460872,19150265⟩,
  ⟨141,142,9,.progression 15,3925735385,17737395⟩,
  ⟨142,143,9,.progression 15,3734385933,16280807⟩,
  ⟨143,144,9,.progression 15,4753511894,20073874⟩,
  ⟨144,145,9,.progression 15,5651662151,23094476⟩,
  ⟨145,146,9,.progression 15,3211255083,12684616⟩,
  ⟨146,147,9,.progression 15,3099396396,11990569⟩,
  ⟨147,148,9,.progression 15,2958160842,11150502⟩,
  ⟨148,149,9,.progression 15,2816448045,10349877⟩,
  ⟨149,150,9,.progression 15,4506824482,16240809⟩,
  ⟨150,151,9,.progression 15,5150093732,18164727⟩,
  ⟨151,152,9,.progression 14,4073870390,14033013⟩,
  ⟨152,153,9,.progression 14,3911499112,13118220⟩,
  ⟨153,154,9,.progression 14,2981692575,9702390⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 723 337 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 337 723 63946856835 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨154,155,9,.progression 14,4259292736,13466311⟩,
  ⟨155,156,9,.progression 14,2730294070,8446038⟩,
  ⟨156,157,9,.progression 14,4529633605,13632411⟩,
  ⟨157,158,9,.progression 14,3099391610,9140603⟩,
  ⟨158,159,9,.progression 14,3572210717,10352187⟩,
  ⟨159,160,9,.progression 14,3402641762,9676067⟩,
  ⟨160,161,9,.progression 14,3788272410,10602708⟩,
  ⟨161,162,9,.progression 14,4646326826,12827625⟩,
  ⟨162,163,9,.progression 14,3937070259,10746818⟩,
  ⟨163,192,9,.progression 14,2829661863,7662998⟩,
  ⟨192,193,9,.progression 14,3598373291,9683528⟩,
  ⟨193,194,9,.progression 13,3444495840,9225291⟩,
  ⟨194,195,9,.progression 13,3734298272,9842232⟩,
  ⟨195,196,9,.progression 13,2362882273,6104071⟩,
  ⟨196,197,8,.progression 13,5255065527,13361648⟩,
  ⟨197,198,8,.progression 13,3223202555,8102130⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1565 723 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 723 1565 58575986282 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨198,199,8,.progression 13,4453762820,11100601⟩,
  ⟨199,200,8,.progression 13,3258499402,8065948⟩,
  ⟨200,201,8,.progression 13,3124480848,7707533⟩,
  ⟨201,202,8,.progression 13,3280220092,8080702⟩,
  ⟨202,256,8,.progression 13,3138644556,7740784⟩,
  ⟨256,257,8,.progression 13,4092133117,10128592⟩,
  ⟨257,258,8,.progression 13,2879491633,7166109⟩,
  ⟨258,260,8,.progression 13,3739417903,9391554⟩,
  ⟨260,261,8,.progression 13,4051082679,10286394⟩,
  ⟨261,262,8,.progression 13,2964517970,7625842⟩,
  ⟨262,264,8,.progression 13,3050076730,7971132⟩,
  ⟨264,265,7,.progression 13,4801373098,12764276⟩,
  ⟨265,266,7,.progression 13,2986683470,8113568⟩,
  ⟨266,267,7,.progression 13,3427062139,9522415⟩,
  ⟨267,269,7,.progression 13,2728443014,7773317⟩,
  ⟨269,270,7,.progression 13,3665829071,10700013⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3407 1565 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1565 3407 55785857322 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨270,271,7,.progression 13,3664394248,11015568⟩,
  ⟨271,273,7,.progression 13,3516609258,10864800⟩,
  ⟨273,274,7,.progression 13,3664173856,11690524⟩,
  ⟨274,275,6,.progression 13,3359981823,11074033⟩,
  ⟨275,277,6,.progression 13,3357652850,11441968⟩,
  ⟨277,278,6,.progression 13,3341812316,11810722⟩,
  ⟨278,279,6,.progression 13,3326530813,12190384⟩,
  ⟨279,281,6,.progression 13,3665156691,13970081⟩,
  ⟨281,282,6,.progression 13,3046600197,12044389⟩,
  ⟨282,283,5,.progression 13,3583988990,14755146⟩,
  ⟨283,284,5,.progression 13,3324143734,14243279⟩,
  ⟨284,286,5,.progression 13,3391639979,15120565⟩,
  ⟨286,287,5,.progression 13,3729352392,17372513⟩,
  ⟨287,288,5,.progression 13,3187965608,15520308⟩,
  ⟨288,290,5,.progression 13,3593166773,18243984⟩,
  ⟨290,291,5,.progression 13,2840480806,15046679⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7426 3407 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3407 7426 54810055277 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨291,320,5,.progression 13,3791436237,20977998⟩,
  ⟨320,322,5,.progression 13,3153885609,18253813⟩,
  ⟨322,323,5,.progression 13,3177847429,19185928⟩,
  ⟨323,325,5,.progression 13,3769321615,23787973⟩,
  ⟨325,326,4,.progression 13,3665928039,24291043⟩,
  ⟨326,327,4,.progression 13,3442898306,23881994⟩,
  ⟨327,328,4,.progression 12,3234006001,23429641⟩,
  ⟨328,330,4,.progression 12,3280764863,24811164⟩,
  ⟨330,331,4,.progression 12,3313884340,26205311⟩,
  ⟨331,332,4,.progression 12,3227449539,26692508⟩,
  ⟨332,334,4,.progression 12,3680966777,31798267⟩,
  ⟨334,335,4,.geometry,3426126902,28532874⟩,
  ⟨335,336,4,.geometry,3332867961,26263184⟩,
  ⟨336,340,4,.geometry,3241064223,24145336⟩,
  ⟨340,341,3,.geometry,3692111201,26076296⟩,
  ⟨341,345,3,.geometry,3533664881,23654647⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 16198 7426 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7426 16198 55356211900 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨345,349,3,.geometry,3174110537,20114950⟩,
  ⟨349,352,3,.geometry,3437033649,20656575⟩,
  ⟨352,384,3,.geometry,3483806800,19849580⟩,
  ⟨384,389,3,.geometry,3186051581,17144197⟩,
  ⟨389,394,3,.geometry,3510552571,17922980⟩,
  ⟨394,398,3,.geometry,3560007849,17168320⟩,
  ⟨398,402,3,.geometry,3573348248,16304379⟩,
  ⟨402,407,2,.geometry,3515766454,15163614⟩,
  ⟨407,411,2,.geometry,3251262305,13318660⟩,
  ⟨411,418,2,.geometry,3473145482,13475467⟩,
  ⟨418,452,2,.geometry,3301267518,12156120⟩,
  ⟨452,458,2,.geometry,3646515193,12712997⟩,
  ⟨458,463,2,.geometry,3294293512,10875702⟩,
  ⟨463,470,2,.geometry,3368498186,10535974⟩,
  ⟨470,475,1,.geometry,3787052493,11210647⟩,
  ⟨475,482,1,.geometry,3410098059,9562444⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 35347 16198 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 16198 35347 55210983043 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨482,516,1,.geometry,3470925535,9211983⟩,
  ⟨516,522,1,.geometry,3386640821,8517177⟩,
  ⟨522,528,1,.geometry,3417344105,8139072⟩,
  ⟨528,533,1,.geometry,3764332988,8476241⟩,
  ⟨533,540,1,.geometry,3312768594,7056333⟩,
  ⟨540,546,1,.geometry,3396150903,6845097⟩,
  ⟨546,581,1,.geometry,3563091185,6788980⟩,
  ⟨581,589,1,.geometry,3573757969,6435613⟩,
  ⟨589,596,1,.geometry,3504458659,5960915⟩,
  ⟨596,604,0,.geometry,3643859665,5861983⟩,
  ⟨604,611,0,.geometry,3586579914,5471101⟩,
  ⟨611,647,0,.geometry,3445748573,4974319⟩,
  ⟨647,654,0,.geometry,3513886543,4805230⟩,
  ⟨654,662,0,.geometry,3464547515,4487971⟩,
  ⟨662,674,0,.geometry,3686421894,4517866⟩,
  ⟨674,716,0,.geometry,3555616169,4121204⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 77146 35347 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 35347 77146 56387802117 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨716,728,0,.geometry,3651277893,4001151⟩,
  ⟨728,769,0,.geometry,3594954191,3726075⟩,
  ⟨769,782,0,.geometry,3555419438,3481177⟩,
  ⟨782,795,0,.geometry,3720462687,3441963⟩,
  ⟨795,837,0,.geometry,3618837146,3163395⟩,
  ⟨837,852,0,.geometry,3648355915,3010885⟩,
  ⟨852,866,0,.geometry,3670476173,2857646⟩,
  ⟨866,910,0,.geometry,3671715918,2696587⟩,
  ⟨910,924,15,.geometry,3662848716,2546330⟩,
  ⟨924,968,15,.geometry,3786031606,2492787⟩,
  ⟨968,981,15,.geometry,3717494809,2316334⟩,
  ⟨981,1024,15,.geometry,3776224805,2226171⟩,
  ⟨1024,1037,15,.geometry,3660383658,2042670⟩,
  ⟨1037,1051,15,.geometry,3853280507,2032768⟩,
  ⟨1051,1097,15,.geometry,3702926762,1847268⟩,
  ⟨1097,1155,15,.geometry,3689978248,1740316⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 168388 77146 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 77146 168388 59024291995 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1155,1182,15,.geometry,3828633867,1705123⟩,
  ⟨1182,1238,15,.geometry,3807338363,1601686⟩,
  ⟨1238,1291,15,.geometry,3849303875,1529655⟩,
  ⟨1291,1345,15,.geometry,3800151353,1425071⟩,
  ⟨1345,1372,15,.geometry,3935861615,1392387⟩,
  ⟨1372,1377,15,.geometry,3868628787,1289863⟩,
  ⟨1377,1410,15,.geometry,3866000100,1216099⟩,
  ⟨1410,1415,15,.geometry,3983809862,1179932⟩,
  ⟨1415,1420,15,.geometry,3909429538,1091079⟩,
  ⟨1420,1425,15,.geometry,4042129807,1061862⟩,
  ⟨1425,1429,15,.geometry,3978284027,983608⟩,
  ⟨1429,1433,15,.geometry,4000314216,930087⟩,
  ⟨1433,1434,15,.geometry,870543022,194819⟩,
  ⟨1434,1439,15,.off,3294433068,0⟩,
  ⟨1439,1443,15,.off,4214117527,0⟩,
  ⟨1443,1476,15,.off,4197664337,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 350057 168388 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 168388 350057 59462244635 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1476,1480,15,.off,4224136002,0⟩,
  ⟨1480,1485,15,.off,4218669666,0⟩,
  ⟨1485,1490,15,.off,4294772558,0⟩,
  ⟨1490,1495,14,.off,4406176411,0⟩,
  ⟨1495,1499,14,.off,4425016283,0⟩,
  ⟨1499,1539,14,.off,4359552685,0⟩,
  ⟨1539,1544,14,.off,4472737948,0⟩,
  ⟨1544,1549,14,.off,4502302065,0⟩,
  ⟨1549,1554,14,.off,4528511194,0⟩,
  ⟨1554,1600,14,.off,4523137104,0⟩,
  ⟨1600,1605,14,.off,4627185834,0⟩,
  ⟨1605,1610,14,.off,4619154199,0⟩,
  ⟨1610,1615,14,.off,4656512741,0⟩,
  ⟨1615,1666,14,.off,4739297674,0⟩,
  ⟨1666,1671,14,.off,4803993431,0⟩,
  ⟨1671,1676,14,.off,4809048649,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 764117 350057 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 350057 764117 72210204444 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1676,1729,14,.off,4926595384,0⟩,
  ⟨1729,1734,14,.off,4954708484,0⟩,
  ⟨1734,3521,14,.off,378687036,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 845623 764117 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 764117 845623 10259990904 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M78_337 (atoms : Atoms) : Ideal.Paid params 78 337 140788508561 [] :=
  Ideal.Paid.append (o := params) (a := 78) (b := 159) (c := 337)
    (x := 73976144225) (y := 66812364336) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M41_337 (atoms : Atoms) : Ideal.Paid params 41 337 226740639336 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 78) (c := 337)
    (x := 85952130775) (y := 140788508561) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M78_337 atoms)

private theorem M337_1565 (atoms : Atoms) : Ideal.Paid params 337 1565 122522843117 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 723) (c := 1565)
    (x := 63946856835) (y := 58575986282) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1565_7426 (atoms : Atoms) : Ideal.Paid params 1565 7426 110595912599 [] :=
  Ideal.Paid.append (o := params) (a := 1565) (b := 3407) (c := 7426)
    (x := 55785857322) (y := 54810055277) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M337_7426 (atoms : Atoms) : Ideal.Paid params 337 7426 233118755716 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 1565) (c := 7426)
    (x := 122522843117) (y := 110595912599) (xs := []) (ys := [])
    (by decide) (by decide) (M337_1565 atoms) (M1565_7426 atoms)

private theorem M41_7426 (atoms : Atoms) : Ideal.Paid params 41 7426 459859395052 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 337) (c := 7426)
    (x := 226740639336) (y := 233118755716) (xs := []) (ys := [])
    (by decide) (by decide) (M41_337 atoms) (M337_7426 atoms)

private theorem M16198_77146 (atoms : Atoms) : Ideal.Paid params 16198 77146 111598785160 [] :=
  Ideal.Paid.append (o := params) (a := 16198) (b := 35347) (c := 77146)
    (x := 55210983043) (y := 56387802117) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7426_77146 (atoms : Atoms) : Ideal.Paid params 7426 77146 166954997060 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 16198) (c := 77146)
    (x := 55356211900) (y := 111598785160) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M16198_77146 atoms)

private theorem M77146_350057 (atoms : Atoms) : Ideal.Paid params 77146 350057 118486536630 [] :=
  Ideal.Paid.append (o := params) (a := 77146) (b := 168388) (c := 350057)
    (x := 59024291995) (y := 59462244635) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M350057_845623 (atoms : Atoms) : Ideal.Paid params 350057 845623 82470195348 [] :=
  Ideal.Paid.append (o := params) (a := 350057) (b := 764117) (c := 845623)
    (x := 72210204444) (y := 10259990904) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M77146_845623 (atoms : Atoms) : Ideal.Paid params 77146 845623 200956731978 [] :=
  Ideal.Paid.append (o := params) (a := 77146) (b := 350057) (c := 845623)
    (x := 118486536630) (y := 82470195348) (xs := []) (ys := [])
    (by decide) (by decide) (M77146_350057 atoms) (M350057_845623 atoms)

private theorem M7426_845623 (atoms : Atoms) : Ideal.Paid params 7426 845623 367911729038 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 77146) (c := 845623)
    (x := 166954997060) (y := 200956731978) (xs := []) (ys := [])
    (by decide) (by decide) (M7426_77146 atoms) (M77146_845623 atoms)

private theorem M41_845623 (atoms : Atoms) : Ideal.Paid params 41 845623 827771124090 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 7426) (c := 845623)
    (x := 459859395052) (y := 367911729038) (xs := []) (ys := [])
    (by decide) (by decide) (M41_7426 atoms) (M7426_845623 atoms)

private theorem budget : ticks 171952246058 ≤ params.sharpMainLo - ticks 827771124090 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 171952246058 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 827771124090) (amount := 171952246058)
    valid logRange (M41_845623 atoms) budget

end Ideal.G539
