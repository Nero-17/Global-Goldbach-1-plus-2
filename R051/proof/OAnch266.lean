import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G266 and Blocks.VerifiedGroups.V266. -/
namespace Ideal.G266

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1414260412086632,1429817276619584,29,207731⟩
def heads : Array DesignQuote := #[
  ⟨1,4,12033303532480346925,4015165551562317711,6501587679759765088184367⟩,
  ⟨1,5,23312902540331215662,6359980079705665980,6039465026051350412798713⟩,
  ⟨2,5,30005834669542044120,7192520968349821096,5927918178604491698050452⟩,
  ⟨2,6,54679596305570174976,11300556982965007376,5578338326337996975937598⟩,
  ⟨2,7,88184747618417122400,16580341605885535389,5297479299730727712017869⟩,
  ⟨2,8,131996824975663566980,23129775035107175678,5089415456035207154800739⟩,
  ⟨3,8,199149275994926987640,30161544077940598008,5021796215855367611945360⟩,
  ⟨4,8,294700479822242389105,38904101616392669926,5005687414495854397931052⟩,
  ⟨5,8,399826603622669689528,47373815993457956256,5000933997701243941336665⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17915843669,655273784⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16725488491,576069369⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13947815042,411759875⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,7,.progression 5,12557775886,340495380⟩,
  ⟨22,24,7,.progression 5,11962058692,312198918⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 5,10926053127,266220885⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86597053118 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9670941720,214074470⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8675555941,177030313⟩,
  ⟨35,66,7,.progression 4,8390331303,167197252⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 3,7631700282,141135405⟩,
  ⟨70,72,7,.progression 3,7196799122,127273711⟩,
  ⟨72,75,7,.progression 3,6999618048,121291829⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 2,6464856781,105494327⟩,
  ⟨79,80,7,.progression 2,6152789863,96495420⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 2,5735022180,85110552⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68152718519 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5261345703,72977780⟩,
  ⟨84,85,7,.progression 1,10009692134,133720282⟩,
  ⟨85,86,7,.progression 1,9454731812,121153036⟩,
  ⟨86,87,7,.progression 1,4518489595,56083580⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,6,.progression 0,7918330803,89016919⟩,
  ⟨90,91,6,.progression 0,3727960320,40057805⟩,
  ⟨91,92,6,.progression 0,3673677055,39046315⟩,
  ⟨92,93,6,.progression 0,6812080994,68647653⟩,
  ⟨93,94,6,.progression 0,3254847530,31813396⟩,
  ⟨94,95,6,.progression 0,3136016096,29925719⟩,
  ⟨95,96,6,.progression 12,6016097541,55828223⟩,
  ⟨96,97,6,.progression 12,5683008796,50438653⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10501577848,87873798⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80844439386 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2427734623,19218615⟩,
  ⟨129,130,6,.progression 12,6797510757,51420538⟩,
  ⟨130,131,6,.progression 12,6477261542,47543261⟩,
  ⟨131,132,6,.progression 12,2045828642,14547670⟩,
  ⟨132,133,6,.progression 12,3952823256,27579383⟩,
  ⟨133,134,6,.progression 12,5665365781,38602119⟩,
  ⟨134,135,6,.progression 12,3649175768,24447752⟩,
  ⟨135,136,6,.progression 12,1757017789,11568769⟩,
  ⟨136,137,6,.progression 12,6610818061,42459620⟩,
  ⟨137,138,6,.progression 11,1559829102,9695754⟩,
  ⟨138,139,6,.progression 11,4502520895,27321792⟩,
  ⟨139,140,6,.progression 11,4315256765,25532172⟩,
  ⟨140,141,6,.progression 11,4107933929,23645869⟩,
  ⟨141,142,6,.progression 11,3932899387,22130307⟩,
  ⟨142,143,6,.progression 11,3743389319,20570028⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61951649265 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4767697113,25679316⟩,
  ⟨144,145,6,.progression 11,5672213083,29966225⟩,
  ⟨145,146,6,.progression 11,3225342090,16731049⟩,
  ⟨146,147,6,.progression 11,3114583564,15993261⟩,
  ⟨147,148,6,.progression 11,2974743510,15101988⟩,
  ⟨148,149,6,.progression 11,2834439973,14254825⟩,
  ⟨149,150,6,.progression 11,4538685020,22693303⟩,
  ⟨150,151,5,.progression 11,5190350891,25838793⟩,
  ⟨151,152,5,.progression 10,4106523543,20193679⟩,
  ⟨152,153,5,.progression 10,3943490755,19110078⟩,
  ⟨153,154,5,.progression 10,3006689383,14351552⟩,
  ⟨154,155,5,.progression 10,4295933074,20245027⟩,
  ⟨155,156,5,.progression 10,2754286774,12871335⟩,
  ⟨156,157,5,.progression 10,4570642527,21177769⟩,
  ⟨157,158,5,.progression 10,3128153477,14429028⟩,
  ⟨158,159,5,.progression 10,3606157287,16596064⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62035165356 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3435940668,15810756⟩,
  ⟨160,161,5,.progression 10,3826436550,17652575⟩,
  ⟨161,162,5,.progression 10,4694559564,21770436⟩,
  ⟨162,163,5,.progression 10,3979235005,18601313⟩,
  ⟨163,192,5,.progression 10,2860839570,13499177⟩,
  ⟨192,193,5,.progression 10,3639321157,17395588⟩,
  ⟨193,194,5,.progression 10,3484903835,16895190⟩,
  ⟨194,195,5,.progression 10,3779270895,18573440⟩,
  ⟨195,196,5,.progression 10,2392434407,12017210⟩,
  ⟨196,197,5,.progression 10,5323227835,27347993⟩,
  ⟨197,198,5,.progression 10,3270740259,17204428⟩,
  ⟨198,199,5,.progression 10,4527303889,24394258⟩,
  ⟨199,200,5,.progression 10,3319139388,18414096⟩,
  ⟨200,201,5,.progression 10,3188401006,18154810⟩,
  ⟨201,202,5,.progression 10,3354394412,19690287⟩,
  ⟨202,256,5,.progression 10,3216334602,19458433⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 58589363032 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4202774315,26253256⟩,
  ⟨257,258,5,.progression 10,2963690294,19087177⟩,
  ⟨258,260,4,.progression 10,3856193978,25799467⟩,
  ⟨260,261,4,.progression 10,4180155503,29037739⟩,
  ⟨261,262,4,.progression 10,3060895811,22079177⟩,
  ⟨262,264,4,.progression 10,3151396506,23661623⟩,
  ⟨264,265,4,.progression 10,4965617794,38730094⟩,
  ⟨265,266,4,.progression 10,3094591923,25180049⟩,
  ⟨266,267,4,.progression 10,3557439920,30150569⟩,
  ⟨267,269,4,.progression 10,2837835221,25088103⟩,
  ⟨269,270,4,.progression 10,3819906120,35096616⟩,
  ⟨270,271,4,.progression 10,3826903563,36758570⟩,
  ⟨271,273,3,.progression 10,3680033299,36768744⟩,
  ⟨273,274,3,.progression 10,3833778958,40144053⟩,
  ⟨274,275,3,.progression 10,3516287723,38518840⟩,
  ⟨275,277,3,.progression 10,3517661132,40256693⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 58557772830 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 10,3505261081,42019143⟩,
  ⟨278,279,3,.progression 10,3493451679,43799682⟩,
  ⟨279,281,3,.progression 9,3854218497,50535924⟩,
  ⟨281,282,3,.progression 9,3207818529,43808272⟩,
  ⟨282,283,3,.progression 9,3781108469,53958261⟩,
  ⟨283,284,3,.progression 9,3516903389,52331592⟩,
  ⟨284,286,2,.progression 9,3593330860,55790266⟩,
  ⟨286,287,2,.geometry,3952016274,58274112⟩,
  ⟨287,288,2,.geometry,3379102006,47145257⟩,
  ⟨288,290,2,.geometry,3809488399,50433901⟩,
  ⟨290,291,2,.geometry,3012227889,37830299⟩,
  ⟨291,320,2,.geometry,4021740297,47848241⟩,
  ⟨320,322,1,.geometry,3345565908,37647605⟩,
  ⟨322,323,1,.geometry,3369044673,36000868⟩,
  ⟨323,325,1,.geometry,3993610608,40415981⟩,
  ⟨325,326,1,.geometry,3888656632,37146021⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 58458530615 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3656833817,33087299⟩,
  ⟨327,328,1,.geometry,3439593976,29482531⟩,
  ⟨328,330,1,.geometry,3494214183,28370295⟩,
  ⟨330,331,1,.geometry,3534820263,27126800⟩,
  ⟨331,332,1,.geometry,3448052449,25000357⟩,
  ⟨332,334,1,.geometry,3938823688,27021947⟩,
  ⟨334,335,1,.geometry,3672258535,23816337⟩,
  ⟨335,336,1,.geometry,3578562245,21921831⟩,
  ⟨336,340,0,.geometry,3476038442,20154067⟩,
  ⟨340,341,0,.geometry,3958872575,21765837⟩,
  ⟨341,345,0,.geometry,3791919129,19744492⟩,
  ⟨345,349,0,.geometry,3408900039,16789913⟩,
  ⟨349,352,0,.geometry,3694338718,17242008⟩,
  ⟨352,384,0,.geometry,3747865931,16568411⟩,
  ⟨384,389,0,.geometry,3430856688,14310233⟩,
  ⟨389,394,0,.geometry,3783778160,14960282⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 58413091478 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3841061896,14330370⟩,
  ⟨398,402,0,.geometry,3859480739,13609241⟩,
  ⟨402,407,0,.geometry,3802808739,12657047⟩,
  ⟨407,411,0,.geometry,3530340933,11117067⟩,
  ⟨411,418,0,.geometry,3787230967,11247954⟩,
  ⟨418,452,0,.geometry,3614984091,10146699⟩,
  ⟨452,458,12,.geometry,4006401989,10611524⟩,
  ⟨458,463,12,.geometry,3620027892,9077937⟩,
  ⟨463,470,12,.geometry,3702220445,8794367⟩,
  ⟨470,475,12,.geometry,4165201483,9357518⟩,
  ⟨475,482,12,.geometry,3754718369,7981765⟩,
  ⟨482,516,12,.geometry,3826111284,7689237⟩,
  ⟨516,522,12,.geometry,3737582586,7109284⟩,
  ⟨522,528,12,.geometry,3776104378,6793681⟩,
  ⟨528,533,12,.geometry,4164982543,7075117⟩,
  ⟨533,540,12,.geometry,3670289210,5889922⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 61013036274 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3767876461,5713605⟩,
  ⟨546,581,12,.geometry,3958838194,5666765⟩,
  ⟨581,589,12,.geometry,3976674168,5371811⟩,
  ⟨589,596,12,.geometry,3905687325,4975583⟩,
  ⟨596,604,12,.geometry,4073942458,4893006⟩,
  ⟨604,611,12,.geometry,4030171456,4566738⟩,
  ⟨611,647,12,.geometry,3892876141,4152075⟩,
  ⟨647,654,12,.geometry,3991624843,4010939⟩,
  ⟨654,662,12,.geometry,3957807079,3746124⟩,
  ⟨662,674,12,.geometry,4236331843,3771080⟩,
  ⟨674,716,12,.geometry,4111174916,3439987⟩,
  ⟨716,728,12,.geometry,4248663929,3339781⟩,
  ⟨728,769,12,.geometry,4210249516,3110176⟩,
  ⟨769,782,12,.geometry,4192253675,2905761⟩,
  ⟨782,795,12,.geometry,4417282950,2873032⟩,
  ⟨795,837,12,.geometry,4327103889,2640512⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 65363735818 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,11,.geometry,4391805871,2513214⟩,
  ⟨852,866,11,.geometry,4419540554,2385307⟩,
  ⟨866,906,11,.geometry,3377062740,1730147⟩,
  ⟨906,910,11,.off,1044350433,0⟩,
  ⟨910,924,11,.off,4429412114,0⟩,
  ⟨924,968,11,.off,4600494055,0⟩,
  ⟨968,981,11,.off,4540062457,0⟩,
  ⟨981,1024,11,.off,4635928959,0⟩,
  ⟨1024,1037,11,.off,4517705594,0⟩,
  ⟨1037,1051,11,.off,4782536904,0⟩,
  ⟨1051,1097,11,.off,4622334510,0⟩,
  ⟨1097,1155,11,.off,4633456995,0⟩,
  ⟨1155,1182,11,.off,4837381109,0⟩,
  ⟨1182,1238,11,.off,4840864604,0⟩,
  ⟨1238,1291,11,.off,4925834612,0⟩,
  ⟨1291,1345,11,.off,4895592278,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 69500992457 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1354,11,.off,1560477373,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 207731 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 207731 1560477373 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148997157905 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68152718519) (y := 80844439386) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235594211023 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86597053118) (y := 148997157905) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 120624528388 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62035165356) (y := 58589363032) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 182576177653 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61951649265) (y := 120624528388) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 418170388676 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235594211023) (y := 182576177653) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 116871622093 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 58458530615) (y := 58413091478) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 175429394923 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 58557772830) (y := 116871622093) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 126376772092 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 61013036274) (y := 65363735818) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_207731 (atoms : Atoms) : Ideal.Paid params 98458 207731 71061469830 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 207731)
    (x := 69500992457) (y := 1560477373) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_207731 (atoms : Atoms) : Ideal.Paid params 20670 207731 197438241922 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 207731)
    (x := 126376772092) (y := 71061469830) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_207731 atoms)

private theorem M1996_207731 (atoms : Atoms) : Ideal.Paid params 1996 207731 372867636845 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 207731)
    (x := 175429394923) (y := 197438241922) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_207731 atoms)

private theorem M29_207731 (atoms : Atoms) : Ideal.Paid params 29 207731 791038025521 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 207731)
    (x := 418170388676) (y := 372867636845) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_207731 atoms)

private theorem budget : ticks 208860010493 ≤ params.sharpMainLo - ticks 791038025521 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 208860010493 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 791038025521) (amount := 208860010493)
    valid logRange (M29_207731 atoms) budget

end Ideal.G266
