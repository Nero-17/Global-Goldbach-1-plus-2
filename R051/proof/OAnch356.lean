import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G356 and Blocks.VerifiedGroups.V356. -/
namespace Ideal.G356

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4000000000000000,4020000000000000,29,343506⟩
def heads : Array DesignQuote := #[
  ⟨1,4,7155158442671301950,2387471220864456510,6501587526453717462417643⟩,
  ⟨1,5,13862154856769481535,3781729348534644367,6039464883642056172196782⟩,
  ⟨2,5,17841860739839209566,4276769312965857135,5927918038825448274557263⟩,
  ⟨2,6,32513201594575319787,6719462555179048613,5578338194801971738204844⟩,
  ⟨2,7,52435801160364506664,9858893215685853630,5297479174817298281648199⟩,
  ⟨2,8,78487032197269427135,13753274063606311949,5089415336027878680369293⟩,
  ⟨3,8,118416764483538435488,17934458128357530907,5021796097442486365796419⟩,
  ⟨4,8,175232772041728096853,23132899948940572148,5005687296462815244214954⟩,
  ⟨5,8,237742155840677870585,28169105570977039778,5000933879780289339485998⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17893398966,642151917⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16702904609,563931803⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13925146303,399731381⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12536309040,328266813⟩,
  ⟨22,24,8,.progression 5,11941103115,299878005⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10905979998,253727766⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86392529716 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9651924140,203331834⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 5,8657288847,167694653⟩,
  ⟨35,66,7,.progression 4,8372007278,158141446⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7613221001,133352006⟩,
  ⟨70,72,7,.progression 4,7178225306,120177922⟩,
  ⟨72,75,7,.progression 4,6980997236,114492200⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6446105944,99658358⟩,
  ⟨79,80,7,.progression 3,6133957756,91189640⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5716073852,80475456⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67918314875 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5242256736,69273095⟩,
  ⟨84,85,7,.progression 2,9971350206,126623260⟩,
  ⟨85,86,7,.progression 2,9416204974,114242625⟩,
  ⟨86,87,7,.progression 2,4499152460,52693273⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7881588737,83327178⟩,
  ⟨90,91,7,.progression 1,3710288342,37529913⟩,
  ⟨91,92,7,.progression 1,3656168191,36590475⟩,
  ⟨92,93,7,.progression 1,6778673213,64408903⟩,
  ⟨93,94,7,.progression 0,3238596194,29684791⟩,
  ⟨94,95,7,.progression 0,3120119200,27784739⟩,
  ⟨95,96,7,.progression 0,5985064779,51638543⟩,
  ⟨96,97,7,.progression 0,5652963702,46757492⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 0,10443625481,81740536⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80418347038 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 0,2413147450,17945753⟩,
  ⟨129,130,6,.progression 12,6753489022,47698788⟩,
  ⟨130,131,6,.progression 12,6433057327,43793073⟩,
  ⟨131,132,6,.progression 12,2031025977,13287010⟩,
  ⟨132,133,6,.progression 12,3923129966,25044399⟩,
  ⟨133,134,6,.progression 12,5620652865,34772680⟩,
  ⟨134,135,6,.progression 12,3619279804,21881209⟩,
  ⟨135,136,6,.progression 12,1742021974,10278051⟩,
  ⟨136,137,6,.progression 12,6550524852,37248274⟩,
  ⟨137,138,6,.progression 12,1544682642,8501886⟩,
  ⟨138,139,6,.progression 12,4456934323,24039787⟩,
  ⟨139,140,6,.progression 12,4269507978,22554346⟩,
  ⟨140,141,6,.progression 12,4061997316,20989278⟩,
  ⟨141,142,6,.progression 12,3886796199,19732382⟩,
  ⟨142,143,6,.progression 11,3697097286,18292780⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61369404677 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4705740309,22621030⟩,
  ⟨144,145,6,.progression 11,5594451208,26113722⟩,
  ⟨145,146,6,.progression 11,3178479028,14400206⟩,
  ⟨146,147,6,.progression 11,3067585290,13649751⟩,
  ⟨147,148,6,.progression 11,2927568126,12741851⟩,
  ⟨148,149,6,.progression 11,2787077867,11877153⟩,
  ⟨149,150,6,.progression 11,4459489651,18706258⟩,
  ⟨150,151,6,.progression 11,5095518597,21019336⟩,
  ⟨151,152,6,.progression 11,4030270827,16376089⟩,
  ⟨152,153,6,.progression 11,3869300452,15569072⟩,
  ⟨153,154,6,.progression 11,2949206338,11758282⟩,
  ⟨154,155,6,.progression 11,4212403331,16683917⟩,
  ⟨155,156,6,.progression 11,2699977003,10658006⟩,
  ⟨156,157,6,.progression 10,4478721984,17487613⟩,
  ⟨157,158,6,.progression 10,3064200263,11775886⟩,
  ⟨158,159,6,.progression 10,3531250147,13392749⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60906071342 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3363144539,12583827⟩,
  ⟨160,161,6,.progression 10,3743758493,13861240⟩,
  ⟨161,162,5,.progression 10,4587870276,16861350⟩,
  ⟨162,163,5,.progression 10,3884018199,14206443⟩,
  ⟨163,192,5,.progression 10,2789171311,10182117⟩,
  ⟨192,193,5,.progression 10,3543383471,12941751⟩,
  ⟨193,194,5,.progression 10,3388614260,12412566⟩,
  ⟨194,195,5,.progression 10,3670609198,13503019⟩,
  ⟨195,196,5,.progression 10,2319675996,8610957⟩,
  ⟨196,197,5,.progression 10,5152775383,19344181⟩,
  ⟨197,198,5,.progression 10,3160744186,12024785⟩,
  ⟨198,199,5,.progression 10,4367846887,16865591⟩,
  ⟨199,200,5,.progression 10,3195980313,12581890⟩,
  ⟨200,201,5,.progression 10,3064821442,12288188⟩,
  ⟨201,202,5,.progression 10,3217941731,13194824⟩,
  ⟨202,256,5,.progression 10,3079393093,12922950⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56744134457 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4015355843,17285551⟩,
  ⟨257,258,5,.progression 10,2825789502,12473151⟩,
  ⟨258,260,5,.progression 10,3670202519,16719286⟩,
  ⟨260,261,5,.progression 10,3976653522,18682681⟩,
  ⟨261,262,5,.progression 10,2910469915,14112520⟩,
  ⟨262,264,5,.progression 10,2994939686,15028186⟩,
  ⟨264,265,5,.progression 10,4716660977,24463848⟩,
  ⟨265,266,5,.progression 10,2937711473,15816903⟩,
  ⟨266,267,5,.progression 10,3375122276,18847393⟩,
  ⟨267,269,5,.progression 10,2690717191,15611295⟩,
  ⟨269,270,5,.progression 10,3619746110,21756195⟩,
  ⟨270,271,5,.progression 10,3623833982,22695457⟩,
  ⟨271,273,4,.progression 10,3480121179,22628525⟩,
  ⟨273,274,4,.progression 10,3624689017,24624085⟩,
  ⟨274,275,4,.progression 10,3323754044,23559028⟩,
  ⟨275,277,4,.progression 10,3324285563,24559257⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 55418916160 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3311722868,25571554⟩,
  ⟨278,279,4,.progression 10,3299716191,26597632⟩,
  ⟨279,281,4,.progression 10,3639439452,30709448⟩,
  ⟨281,282,4,.progression 10,3028242444,26641788⟩,
  ⟨282,283,4,.progression 10,3568359017,32838790⟩,
  ⟨283,284,4,.progression 10,3318027155,31868713⟩,
  ⟨284,286,4,.progression 10,3394130738,33993459⟩,
  ⟨286,287,3,.progression 9,3733586500,39178806⟩,
  ⟨287,288,3,.progression 9,3192909874,35057026⟩,
  ⟨288,290,3,.progression 9,3600214459,41265929⟩,
  ⟨290,291,3,.progression 9,2847270919,34077265⟩,
  ⟨291,320,3,.progression 9,3802234583,47567288⟩,
  ⟨320,322,3,.geometry,3164419432,38762840⟩,
  ⟨322,323,3,.geometry,3189986419,37067321⟩,
  ⟨323,325,3,.geometry,3785693930,41613222⟩,
  ⟨325,326,3,.geometry,3690850700,38246396⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 55127862158 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3469231705,34067443⟩,
  ⟨327,328,2,.geometry,3257831791,30355890⟩,
  ⟨328,330,2,.geometry,3303980365,29210706⟩,
  ⟨330,331,2,.geometry,3336298895,27930375⟩,
  ⟨331,332,2,.geometry,3248231334,25740940⟩,
  ⟨332,334,2,.geometry,3703468283,27822415⟩,
  ⟨334,335,1,.geometry,3445303714,24521845⟩,
  ⟨335,336,1,.geometry,3347363015,22571219⟩,
  ⟨336,340,1,.geometry,3250918845,20751088⟩,
  ⟨340,341,1,.geometry,3703590121,22410603⟩,
  ⟨341,345,1,.geometry,3548524242,20329379⟩,
  ⟨345,349,1,.geometry,3191156182,17287277⟩,
  ⟨349,352,1,.geometry,3459516948,17752763⟩,
  ⟨352,384,1,.geometry,3510858173,17059213⟩,
  ⟨384,389,1,.geometry,3215127203,14734141⟩,
  ⟨389,394,1,.geometry,3547143712,15403446⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54906493271 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3602303263,14754874⟩,
  ⟨398,402,1,.geometry,3621042091,14012382⟩,
  ⟨402,407,0,.geometry,3558416450,13031980⟩,
  ⟨407,411,0,.geometry,3293596769,11446382⟩,
  ⟨411,418,0,.geometry,3521760089,11581146⟩,
  ⟨418,452,0,.geometry,3350703454,10447268⟩,
  ⟨452,458,0,.geometry,3704996341,10925861⟩,
  ⟨458,463,0,.geometry,3350754145,9346846⟩,
  ⟨463,470,0,.geometry,3430046964,9054875⟩,
  ⟨470,475,0,.geometry,3862840625,9634707⟩,
  ⟨475,482,0,.geometry,3485710293,8218201⟩,
  ⟨482,516,0,.geometry,3555790886,7917006⟩,
  ⟨516,522,0,.geometry,3477269902,7319873⟩,
  ⟨522,528,0,.geometry,3517062572,6994920⟩,
  ⟨528,533,0,.geometry,3883898588,7284692⟩,
  ⟨533,540,0,.geometry,3426756477,6064388⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56800984310 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3517582103,5882848⟩,
  ⟨546,581,12,.geometry,3684074592,5834620⟩,
  ⟨581,589,12,.geometry,3688446315,5530928⟩,
  ⟨589,596,12,.geometry,3610131799,5122962⟩,
  ⟨596,604,12,.geometry,3752237896,5037937⟩,
  ⟨604,611,12,.geometry,3698487753,4702003⟩,
  ⟨611,647,12,.geometry,3558675297,4275057⟩,
  ⟨647,654,12,.geometry,3634673065,4129739⟩,
  ⟨654,662,12,.geometry,3589386920,3857079⟩,
  ⟨662,674,12,.geometry,3825741079,3882772⟩,
  ⟨674,716,12,.geometry,3696506273,3541871⟩,
  ⟨716,728,12,.geometry,3802921907,3438696⟩,
  ⟨728,769,12,.geometry,3751289461,3202289⟩,
  ⟨769,782,12,.geometry,3717376125,2991818⟩,
  ⟨782,795,12,.geometry,3897831935,2958117⟩,
  ⟨795,837,12,.geometry,3799274974,2718709⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 59291744939 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3838601646,2587639⟩,
  ⟨852,866,12,.geometry,3870616622,2455942⟩,
  ⟨866,910,12,.geometry,3880922991,2317524⟩,
  ⟨910,924,12,.geometry,3895502195,2188390⟩,
  ⟨924,968,12,.geometry,4054745765,2142375⟩,
  ⟨968,981,12,.geometry,4010497738,1990728⟩,
  ⟨981,1024,12,.geometry,4104642949,1913240⟩,
  ⟨1024,1037,12,.geometry,4009305388,1755535⟩,
  ⟨1037,1051,12,.geometry,4254674350,1747026⟩,
  ⟨1051,1091,12,.geometry,3377258571,1307879⟩,
  ⟨1091,1097,12,.off,744533204,0⟩,
  ⟨1097,1155,11,.off,4140010076,0⟩,
  ⟨1155,1182,11,.off,4301818370,0⟩,
  ⟨1182,1238,11,.off,4284259205,0⟩,
  ⟨1238,1291,11,.off,4338112181,0⟩,
  ⟨1291,1345,11,.off,4289574058,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 61415481587 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4450106918,0⟩,
  ⟨1372,1377,11,.off,4381630940,0⟩,
  ⟨1377,1410,11,.off,4386252044,0⟩,
  ⟨1410,1415,11,.off,4528220475,0⟩,
  ⟨1415,1420,11,.off,4451917475,0⟩,
  ⟨1420,1425,11,.off,4611909036,0⟩,
  ⟨1425,1429,11,.off,4548009258,0⟩,
  ⟨1429,1433,11,.off,4582504980,0⟩,
  ⟨1433,1439,11,.off,4781764487,0⟩,
  ⟨1439,1443,11,.off,4847817622,0⟩,
  ⟨1443,1474,11,.off,2930743295,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 343506 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 343506 48500876530 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148336661913 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67918314875) (y := 80418347038) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234729191629 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86392529716) (y := 148336661913) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117650205799 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60906071342) (y := 56744134457) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 179019610476 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61369404677) (y := 117650205799) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413748802105 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234729191629) (y := 179019610476) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 110034355429 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 55127862158) (y := 54906493271) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 165453271589 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 55418916160) (y := 110034355429) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 116092729249 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56800984310) (y := 59291744939) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_343506 (atoms : Atoms) : Ideal.Paid params 98458 343506 109916358117 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 343506)
    (x := 61415481587) (y := 48500876530) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_343506 (atoms : Atoms) : Ideal.Paid params 20670 343506 226009087366 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 343506)
    (x := 116092729249) (y := 109916358117) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_343506 atoms)

private theorem M1996_343506 (atoms : Atoms) : Ideal.Paid params 1996 343506 391462358955 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 343506)
    (x := 165453271589) (y := 226009087366) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_343506 atoms)

private theorem M29_343506 (atoms : Atoms) : Ideal.Paid params 29 343506 805211161060 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 343506)
    (x := 413748802105) (y := 391462358955) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_343506 atoms)

private theorem budget : ticks 194728108359 ≤ params.sharpMainLo - ticks 805211161060 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 194728108359 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 805211161060) (amount := 194728108359)
    valid logRange (M29_343506 atoms) budget

end Ideal.G356
