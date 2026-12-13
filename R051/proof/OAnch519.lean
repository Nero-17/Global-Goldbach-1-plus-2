import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G519 and Blocks.VerifiedGroups.V519. -/
namespace Ideal.G519

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨10983040000000000,11510225920000000,41,672183⟩
def heads : Array DesignQuote := #[
  ⟨1,4,4764746116931891089,1589859832957701396,7174165448045803139443524⟩,
  ⟨1,5,9231053424271526747,2518321283963183182,6664237021591567131983077⟩,
  ⟨2,5,11881210343903627681,2847977259825803681,6541150849688820509492625⟩,
  ⟨2,6,21651115590659652233,4474610425534003091,6155407578815034219366296⟩,
  ⟨2,7,34917926486644897971,6565213512966571067,5845494181702761473452834⟩,
  ⟨2,8,52265900891810266703,9158551447363394299,5615906500669878568839961⟩,
  ⟨2,9,74285098615725370829,12283004421698261389,5450930496376760733802027⟩,
  ⟨2,10,100592036355306836415,15911704904911943227,5308256724483368301396698⟩,
  ⟨2,11,131965966771740300125,20080174597422887779,5198153783993832699808241⟩,
  ⟨3,11,215155655600764232571,28389006485600582203,5065473468726387731726609⟩,
  ⟨4,11,361200275517628941204,41213442561921621334,5026326734483934164642085⟩,
  ⟨5,11,587710546575066173407,58828626522290204207,5009841384630250456762631⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨21,22,11,.progression 8,12604674790,344884606⟩,
  ⟨22,24,11,.progression 7,12008566230,315810416⟩,
  ⟨24,25,12,.geometry,0,0⟩,
  ⟨25,27,11,.progression 7,10971889428,267704529⟩,
  ⟨27,28,12,.geometry,0,0⟩,
  ⟨28,29,12,.geometry,0,0⟩,
  ⟨29,31,11,.progression 6,9715989979,214872720⟩,
  ⟨31,32,12,.geometry,0,0⟩,
  ⟨32,33,12,.geometry,0,0⟩,
  ⟨33,35,10,.progression 6,8718716395,176650178⟩,
  ⟨35,66,10,.progression 5,8432323485,166260707⟩,
  ⟨66,67,12,.geometry,0,0⟩,
  ⟨67,70,10,.progression 5,7670585653,139956334⟩,
  ⟨70,72,10,.progression 5,7233904202,125975104⟩,
  ⟨72,75,10,.progression 5,7035916522,119940187⟩,
  ⟨75,76,12,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 78 41 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 41 78 86264621465 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨76,79,10,.progression 4,6498968059,104102539⟩,
  ⟨79,80,10,.progression 4,6185625510,95223431⟩,
  ⟨80,81,12,.geometry,0,0⟩,
  ⟨81,82,10,.progression 4,5766151135,83989296⟩,
  ⟨82,83,12,.geometry,0,0⟩,
  ⟨83,84,10,.progression 4,5290540772,72242093⟩,
  ⟨84,85,10,.progression 3,10065989433,132169536⟩,
  ⟨85,86,10,.progression 3,9508766111,119314562⟩,
  ⟨86,87,10,.progression 3,4544655555,55059621⟩,
  ⟨87,88,12,.geometry,0,0⟩,
  ⟨88,89,12,.geometry,0,0⟩,
  ⟨89,90,10,.progression 2,7968482542,87205956⟩,
  ⟨90,91,10,.progression 2,3752895362,39110734⟩,
  ⟨91,92,10,.progression 2,3698580645,38089469⟩,
  ⟨92,93,10,.progression 1,6861575603,66553581⟩,
  ⟨93,94,10,.progression 1,3279510030,30688797⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 159 78 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 78 159 74345490372 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨94,95,10,.progression 1,3160613931,28741752⟩,
  ⟨95,96,10,.progression 1,6065157671,53455442⟩,
  ⟨96,97,10,.progression 1,5731896953,48453927⟩,
  ⟨97,98,12,.geometry,0,0⟩,
  ⟨98,99,9,.progression 0,10594355139,84548836⟩,
  ⟨99,128,12,.geometry,0,0⟩,
  ⟨128,129,9,.progression 0,2449193302,18373593⟩,
  ⟨129,130,9,.progression 0,6857619153,48849507⟩,
  ⟨130,131,9,.progression 0,6534554188,44947300⟩,
  ⟨131,132,9,.progression 0,2063929816,13673126⟩,
  ⟨132,133,9,.progression 0,3987803451,25818477⟩,
  ⟨133,134,9,.progression 15,5715512273,35912269⟩,
  ⟨134,135,9,.progression 15,3681481246,22497675⟩,
  ⟨135,136,9,.progression 15,1772574874,10512964⟩,
  ⟨136,137,9,.progression 15,6669365744,37757104⟩,
  ⟨137,138,9,.progression 15,1573646060,8537941⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 337 159 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 159 337 67339783714 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨138,139,9,.progression 15,4542408100,23981585⟩,
  ⟨139,140,9,.progression 15,4353488237,22326228⟩,
  ⟨140,141,9,.progression 15,4144330944,20580418⟩,
  ⟨141,142,9,.progression 15,3967746310,19176802⟩,
  ⟨142,143,9,.progression 15,3776556542,17730718⟩,
  ⟨143,144,9,.progression 15,4809937317,22020104⟩,
  ⟨144,145,9,.progression 15,5722461025,25544840⟩,
  ⟨145,146,9,.progression 15,3253908544,14166302⟩,
  ⟨146,147,9,.progression 15,3142164189,13479764⟩,
  ⟨147,148,9,.progression 14,3001078395,12545329⟩,
  ⟨148,149,9,.progression 14,2859523488,11579926⟩,
  ⟨149,150,9,.progression 14,4578835490,18082657⟩,
  ⟨150,151,9,.progression 14,5236821959,20100810⟩,
  ⟨151,152,9,.progression 14,4146424014,15472737⟩,
  ⟨152,153,9,.progression 14,3984272043,14566606⟩,
  ⟨153,154,9,.progression 14,3040119351,10869340⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 723 337 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 337 723 64842300114 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨154,155,9,.progression 14,4347249703,15229264⟩,
  ⟨155,156,9,.progression 14,2789102026,9628057⟩,
  ⟨156,157,9,.progression 14,4632952579,15716973⟩,
  ⟨157,158,9,.progression 14,3173424537,10638815⟩,
  ⟨158,159,9,.progression 14,3661313976,12160470⟩,
  ⟨159,160,9,.progression 14,3492063419,11496950⟩,
  ⟨160,161,8,.progression 14,3889113577,12741257⟩,
  ⟨161,162,8,.progression 13,4770174488,15455167⟩,
  ⟨162,163,8,.progression 13,4042165279,12855618⟩,
  ⟨163,192,8,.progression 13,2905300150,9106679⟩,
  ⟨192,193,8,.progression 13,3694716520,11422253⟩,
  ⟨193,194,8,.progression 13,3536866986,10819851⟩,
  ⟨194,195,8,.progression 13,3834584677,11645884⟩,
  ⟨195,196,8,.progression 13,2426475219,7315744⟩,
  ⟨196,197,8,.progression 13,5396862093,16208766⟩,
  ⟨197,198,8,.progression 13,3314684665,9944634⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1565 723 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 723 1565 60099436276 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨198,199,8,.progression 13,4586351153,13778700⟩,
  ⟨199,200,8,.progression 13,3360880267,10140582⟩,
  ⟨200,201,7,.progression 13,3227047201,9794409⟩,
  ⟨201,202,7,.progression 13,3389881708,10391270⟩,
  ⟨202,256,7,.progression 13,3245457269,10065588⟩,
  ⟨256,257,7,.progression 13,4234016660,13318587⟩,
  ⟨257,258,7,.progression 13,2981109218,9518852⟩,
  ⟨258,260,7,.progression 13,3874251529,12621559⟩,
  ⟨260,261,7,.progression 13,4200175073,13969898⟩,
  ⟨261,262,7,.progression 13,3075884853,10459743⟩,
  ⟨262,264,6,.progression 13,3167048617,11042220⟩,
  ⟨264,265,6,.progression 13,4984685646,17839069⟩,
  ⟨265,266,6,.progression 13,3102493034,11444229⟩,
  ⟨266,267,6,.progression 13,3561981156,13543184⟩,
  ⟨267,269,6,.progression 13,2837591952,11144409⟩,
  ⟨269,270,6,.progression 13,3814678406,15445471⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3407 1565 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1565 3407 57838051512 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨270,271,5,.progression 13,3815172197,16018102⟩,
  ⟨271,273,5,.progression 13,3658667008,15894763⟩,
  ⟨273,274,5,.progression 13,3808980461,17211291⟩,
  ⟨274,275,5,.progression 13,3491210345,16395542⟩,
  ⟨275,277,5,.progression 13,3490221335,17025864⟩,
  ⟨277,278,5,.progression 13,3475329957,17661462⟩,
  ⟨278,279,5,.progression 13,3461020768,18309502⟩,
  ⟨279,281,5,.progression 13,3815267756,21072567⟩,
  ⟨281,282,5,.progression 13,3172900482,18232947⟩,
  ⟨282,283,5,.progression 13,3736652909,22415580⟩,
  ⟨283,284,5,.progression 13,3472527346,21704520⟩,
  ⟨284,286,4,.progression 13,3545832480,23105059⟩,
  ⟨286,287,4,.progression 13,3899802352,26619493⟩,
  ⟨287,288,4,.progression 13,3334475692,23840774⟩,
  ⟨288,290,4,.progression 13,3759193544,28084822⟩,
  ⟨290,291,4,.progression 13,2972467641,23208355⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7426 3407 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3407 7426 57236522916 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨291,320,4,.progression 13,3968661680,32416073⟩,
  ⟨320,322,4,.progression 12,3302248877,28223247⟩,
  ⟨322,323,4,.progression 12,3328260732,29633171⟩,
  ⟨323,325,4,.progression 12,3948924142,36704670⟩,
  ⟨325,326,4,.progression 12,3849060573,37445809⟩,
  ⟨326,327,3,.progression 12,3620224206,36786534⟩,
  ⟨327,328,3,.geometry,3400376460,34476848⟩,
  ⟨328,330,3,.geometry,3449335462,33176199⟩,
  ⟨330,331,3,.geometry,3483934960,31722057⟩,
  ⟨331,332,3,.geometry,3392841313,29235396⟩,
  ⟨332,334,3,.geometry,3869344336,31599441⟩,
  ⟨334,335,3,.geometry,3601215620,27850803⟩,
  ⟨335,336,3,.geometry,3502940749,25635369⟩,
  ⟨336,340,3,.geometry,3406199268,23568147⟩,
  ⟨340,341,3,.geometry,3885301582,25452949⟩,
  ⟨341,345,2,.geometry,3718680825,23089189⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 16198 7426 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7426 16198 58214566687 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨345,349,2,.geometry,3338748480,19634107⟩,
  ⟨349,352,2,.geometry,3613624061,20162785⟩,
  ⟨352,384,2,.geometry,3661021262,19375081⟩,
  ⟨384,389,2,.geometry,3346314961,16734370⟩,
  ⟨389,394,2,.geometry,3685248697,17494536⟩,
  ⟨394,398,1,.geometry,3733703503,16757917⟩,
  ⟨398,402,1,.geometry,3742205415,15914628⟩,
  ⟨402,407,1,.geometry,3677478841,14801132⟩,
  ⟨407,411,1,.geometry,3405026509,13000282⟩,
  ⟨411,418,1,.geometry,3642341859,13153340⟩,
  ⟨418,452,1,.geometry,3466785537,11865532⟩,
  ⟨452,458,1,.geometry,3834974593,12409097⟩,
  ⟨458,463,1,.geometry,3469816237,10615722⟩,
  ⟨463,470,1,.geometry,3553508564,10284115⟩,
  ⟨470,475,1,.geometry,4003771176,10942661⟩,
  ⟨475,482,1,.geometry,3614624534,9333858⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 35347 16198 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 16198 35347 58021673392 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨482,516,0,.geometry,3686804964,8991774⟩,
  ⟨516,522,0,.geometry,3595073394,8313577⟩,
  ⟨522,528,0,.geometry,3625340883,7944510⟩,
  ⟨528,533,0,.geometry,3990719656,8273620⟩,
  ⟨533,540,0,.geometry,3509541644,6887654⟩,
  ⟨540,546,0,.geometry,3595292707,6681468⟩,
  ⟨546,581,0,.geometry,3769178260,6626693⟩,
  ⟨581,589,0,.geometry,3777512036,6281773⟩,
  ⟨589,596,0,.geometry,3701252617,5818423⟩,
  ⟨596,604,0,.geometry,3851198750,5721856⟩,
  ⟨604,611,0,.geometry,3800299287,5340317⟩,
  ⟨611,647,0,.geometry,3661036915,4855411⟩,
  ⟨647,654,0,.geometry,3743775903,4690365⟩,
  ⟨654,662,0,.geometry,3701766971,4380690⟩,
  ⟨662,674,0,.geometry,3950731270,4409870⟩,
  ⟨674,716,15,.geometry,3812785256,4022690⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 77146 35347 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 35347 77146 59871551204 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨716,728,15,.geometry,3910267716,3905508⟩,
  ⟨728,769,15,.geometry,3844811163,3637007⟩,
  ⟨769,782,15,.geometry,3797174321,3397963⟩,
  ⟨782,795,15,.geometry,3967692456,3359687⟩,
  ⟨795,837,15,.geometry,3853563336,3087778⟩,
  ⟨837,852,15,.geometry,3878950648,2938914⟩,
  ⟨852,866,15,.geometry,3896141088,2789338⟩,
  ⟨866,910,15,.geometry,3890954920,2632129⟩,
  ⟨910,924,15,.geometry,3889528378,2485464⟩,
  ⟨924,968,15,.geometry,4031445914,2433201⟩,
  ⟨968,981,15,.geometry,3969938560,2260967⟩,
  ⟨981,1024,15,.geometry,4044771438,2172959⟩,
  ⟨1024,1037,15,.geometry,3932725096,1993844⟩,
  ⟨1037,1051,15,.geometry,4153386509,1984179⟩,
  ⟨1051,1097,15,.geometry,4004555975,1803114⟩,
  ⟨1097,1155,15,.geometry,4004217642,1698719⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 168388 77146 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 77146 168388 63112705931 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1155,1182,15,.geometry,4169605568,1664368⟩,
  ⟨1182,1238,15,.geometry,4161617274,1563404⟩,
  ⟨1238,1291,15,.geometry,4223295248,1493095⟩,
  ⟨1291,1345,15,.geometry,4185688334,1391011⟩,
  ⟨1345,1372,15,.geometry,4352625101,1359109⟩,
  ⟨1372,1377,15,.geometry,4296172999,1259035⟩,
  ⟨1377,1378,15,.geometry,58302706,16540⟩,
  ⟨1378,1410,15,.off,4252915938,0⟩,
  ⟨1410,1415,15,.off,4462296639,0⟩,
  ⟨1415,1420,15,.off,4398459954,0⟩,
  ⟨1420,1425,14,.off,4557026390,0⟩,
  ⟨1425,1429,14,.off,4473494780,0⟩,
  ⟨1429,1433,14,.off,4486269965,0⟩,
  ⟨1433,1439,14,.off,4658794546,0⟩,
  ⟨1439,1443,14,.off,4699857629,0⟩,
  ⟨1443,1476,14,.off,4667890465,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 350057 168388 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 168388 350057 66113060098 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1476,1480,14,.off,4683426930,0⟩,
  ⟨1480,1485,14,.off,4663099561,0⟩,
  ⟨1485,1490,14,.off,4732656341,0⟩,
  ⟨1490,1495,14,.off,4861310822,0⟩,
  ⟨1495,1499,14,.off,4901976107,0⟩,
  ⟨1499,1539,14,.off,4849778315,0⟩,
  ⟨1539,1544,14,.off,4996968517,0⟩,
  ⟨1544,1549,14,.off,5052302127,0⟩,
  ⟨1549,1554,14,.off,5104730539,0⟩,
  ⟨1554,1600,14,.off,5122520873,0⟩,
  ⟨1600,1605,14,.off,5265212220,0⟩,
  ⟨1605,1610,14,.off,5281554451,0⟩,
  ⟨1610,1615,14,.off,5350890480,0⟩,
  ⟨1615,3520,14,.off,2030485190,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 672183 350057 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 350057 672183 66896912473 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M78_337 (atoms : Atoms) : Ideal.Paid params 78 337 141685274086 [] :=
  Ideal.Paid.append (o := params) (a := 78) (b := 159) (c := 337)
    (x := 74345490372) (y := 67339783714) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M41_337 (atoms : Atoms) : Ideal.Paid params 41 337 227949895551 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 78) (c := 337)
    (x := 86264621465) (y := 141685274086) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M78_337 atoms)

private theorem M723_3407 (atoms : Atoms) : Ideal.Paid params 723 3407 117937487788 [] :=
  Ideal.Paid.append (o := params) (a := 723) (b := 1565) (c := 3407)
    (x := 60099436276) (y := 57838051512) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M337_3407 (atoms : Atoms) : Ideal.Paid params 337 3407 182779787902 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 723) (c := 3407)
    (x := 64842300114) (y := 117937487788) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M723_3407 atoms)

private theorem M41_3407 (atoms : Atoms) : Ideal.Paid params 41 3407 410729683453 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 337) (c := 3407)
    (x := 227949895551) (y := 182779787902) (xs := []) (ys := [])
    (by decide) (by decide) (M41_337 atoms) (M337_3407 atoms)

private theorem M7426_35347 (atoms : Atoms) : Ideal.Paid params 7426 35347 116236240079 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 16198) (c := 35347)
    (x := 58214566687) (y := 58021673392) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M3407_35347 (atoms : Atoms) : Ideal.Paid params 3407 35347 173472762995 [] :=
  Ideal.Paid.append (o := params) (a := 3407) (b := 7426) (c := 35347)
    (x := 57236522916) (y := 116236240079) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M7426_35347 atoms)

private theorem M35347_168388 (atoms : Atoms) : Ideal.Paid params 35347 168388 122984257135 [] :=
  Ideal.Paid.append (o := params) (a := 35347) (b := 77146) (c := 168388)
    (x := 59871551204) (y := 63112705931) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M168388_672183 (atoms : Atoms) : Ideal.Paid params 168388 672183 133009972571 [] :=
  Ideal.Paid.append (o := params) (a := 168388) (b := 350057) (c := 672183)
    (x := 66113060098) (y := 66896912473) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M35347_672183 (atoms : Atoms) : Ideal.Paid params 35347 672183 255994229706 [] :=
  Ideal.Paid.append (o := params) (a := 35347) (b := 168388) (c := 672183)
    (x := 122984257135) (y := 133009972571) (xs := []) (ys := [])
    (by decide) (by decide) (M35347_168388 atoms) (M168388_672183 atoms)

private theorem M3407_672183 (atoms : Atoms) : Ideal.Paid params 3407 672183 429466992701 [] :=
  Ideal.Paid.append (o := params) (a := 3407) (b := 35347) (c := 672183)
    (x := 173472762995) (y := 255994229706) (xs := []) (ys := [])
    (by decide) (by decide) (M3407_35347 atoms) (M35347_672183 atoms)

private theorem M41_672183 (atoms : Atoms) : Ideal.Paid params 41 672183 840196676154 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 3407) (c := 672183)
    (x := 410729683453) (y := 429466992701) (xs := []) (ys := [])
    (by decide) (by decide) (M41_3407 atoms) (M3407_672183 atoms)

private theorem budget : ticks 159368311493 ≤ params.sharpMainLo - ticks 840196676154 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 159368311493 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 840196676154) (amount := 159368311493)
    valid logRange (M41_672183 atoms) budget

end Ideal.G519
