import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G570 and Blocks.VerifiedGroups.V570. -/
namespace Ideal.G570

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨109830400000000000,115102259200000000,47,1587383⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1583070971198546100,528225856830893181,7537584603315861356825081⟩,
  ⟨1,5,3066986711918602464,836704211541847860,7001824913374292779991926⟩,
  ⟨2,5,3947492717972229332,946231357708883454,6872503608905638295928750⟩,
  ⟨2,6,7193511365246909919,1486675037015688042,6467219877936908618195049⟩,
  ⟨2,7,11601365196941265279,2181271242454736556,6141607307756903577964554⟩,
  ⟨2,8,17365171888994560662,3042899496752086474,5900389484973650327658404⟩,
  ⟨2,9,24680976793572092117,4080989028472319328,5727056349728615867861761⟩,
  ⟨2,10,33421368711405844452,5286613186145607390,5577155203162004355281853⟩,
  ⟨2,11,43845251704352546781,6671573941399045776,5461474817056636748422157⟩,
  ⟨2,12,55912766251909596607,8232611595250920000,5364290396586912392466100⟩,
  ⟨2,13,69565976067378302000,9966902871865548506,5277672028827742378408811⟩,
  ⟨3,13,116392279445310340068,14528746982079744491,5101274608097510117846390⟩,
  ⟨4,13,203452209519160330981,22012347663313429080,5045704634559080593765673⟩,
  ⟨5,13,349493494062251929306,33165745052762228217,5020090160531246023194401⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨26,27,13,.progression 11,10960680537,258656836⟩,
  ⟨27,28,14,.geometry,0,0⟩,
  ⟨28,29,14,.geometry,0,0⟩,
  ⟨29,31,13,.progression 10,9701884026,206292696⟩,
  ⟨31,32,14,.geometry,0,0⟩,
  ⟨32,33,14,.geometry,0,0⟩,
  ⟨33,35,13,.progression 9,8703567986,169006321⟩,
  ⟨35,66,13,.progression 9,8417501557,158989955⟩,
  ⟨66,67,14,.geometry,0,0⟩,
  ⟨67,70,13,.progression 8,7656630146,133543762⟩,
  ⟨70,72,13,.progression 8,7220442584,119920619⟩,
  ⟨72,75,13,.progression 7,7022676731,114018313⟩,
  ⟨75,76,14,.geometry,0,0⟩,
  ⟨76,79,13,.progression 7,6486328570,98485740⟩,
  ⟨79,80,13,.progression 7,6173333600,90004360⟩,
  ⟨80,81,14,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 89 47 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 47 89 73691964339 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨81,82,13,.progression 6,5754320768,79235438⟩,
  ⟨82,83,14,.geometry,0,0⟩,
  ⟨83,84,13,.progression 6,5279229219,67685046⟩,
  ⟨84,85,13,.progression 5,10043922288,123721341⟩,
  ⟨85,86,13,.progression 5,9487296596,111370099⟩,
  ⟨86,87,13,.progression 5,4534143645,51266404⟩,
  ⟨87,88,14,.geometry,0,0⟩,
  ⟨88,89,14,.geometry,0,0⟩,
  ⟨89,90,13,.progression 5,7948630647,80910678⟩,
  ⟨90,91,12,.progression 4,3741994010,36283275⟩,
  ⟨91,92,12,.progression 4,3687439128,35322894⟩,
  ⟨92,93,12,.progression 4,6836928613,61674317⟩,
  ⟨93,94,12,.progression 4,3266512709,28450834⟩,
  ⟨94,95,12,.progression 4,3147083527,26655421⟩,
  ⟨95,96,12,.progression 3,6036942189,49561515⟩,
  ⟨96,97,12,.progression 3,5702170952,44685736⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 182 89 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 89 182 76263437289 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨97,98,14,.geometry,0,0⟩,
  ⟨98,99,12,.progression 3,10535514221,77601703⟩,
  ⟨99,128,14,.geometry,0,0⟩,
  ⟨128,129,12,.progression 3,2435210469,16909993⟩,
  ⟨129,130,12,.progression 2,6817449449,44738110⟩,
  ⟨130,131,12,.progression 2,6495551781,40982920⟩,
  ⟨131,132,12,.progression 1,2051340100,12397785⟩,
  ⟨132,133,12,.progression 1,3963125535,23294332⟩,
  ⟨133,134,12,.progression 1,5679445611,32198297⟩,
  ⟨134,135,12,.progression 1,3657894937,20187982⟩,
  ⟨135,136,12,.progression 1,1761023235,9442873⟩,
  ⟨136,137,12,.progression 1,6624643106,33971419⟩,
  ⟨137,138,12,.progression 0,1562793571,7680696⟩,
  ⟨138,139,12,.progression 0,4510471943,21478483⟩,
  ⟨139,140,12,.progression 0,4322206239,19891954⟩,
  ⟨140,141,12,.progression 0,4113768961,18217721⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 388 182 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 182 388 64909433426 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨141,142,12,.progression 0,3937788113,16870733⟩,
  ⟨142,143,12,.progression 0,3747247717,15481952⟩,
  ⟨143,144,11,.progression 0,4769706149,19084648⟩,
  ⟨144,145,11,.progression 0,5669759463,21950573⟩,
  ⟨145,146,11,.progression 17,3220781649,11961075⟩,
  ⟨146,147,11,.progression 17,3108092027,11224946⟩,
  ⟨147,148,11,.progression 17,2965805408,10333236⟩,
  ⟨148,149,11,.progression 17,2823035305,9482469⟩,
  ⟨149,150,11,.progression 17,4516402630,14730756⟩,
  ⟨150,151,11,.progression 17,5159652189,16266450⟩,
  ⟨151,152,11,.progression 17,4080197044,12426693⟩,
  ⟨152,153,11,.progression 17,3916600774,11625679⟩,
  ⟨153,154,11,.progression 17,2984657811,8606881⟩,
  ⟨154,155,11,.progression 17,4262121621,11958260⟩,
  ⟨155,156,11,.progression 17,2731347966,7506763⟩,
  ⟨156,157,11,.progression 17,4529579487,12131442⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 835 388 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 388 835 62634417909 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨157,158,11,.progression 17,3098308851,8142685⟩,
  ⟨158,159,11,.progression 16,3569778951,9209372⟩,
  ⟨159,160,11,.progression 16,3398899160,8487386⟩,
  ⟨160,161,11,.progression 16,3782496905,9168082⟩,
  ⟨161,162,11,.progression 16,4637151617,10925378⟩,
  ⟨162,163,11,.progression 16,3927401852,9007358⟩,
  ⟨163,192,11,.progression 16,2821440745,6328001⟩,
  ⟨192,193,11,.progression 16,3586030539,7861196⟩,
  ⟨193,194,11,.progression 16,3430928587,7378364⟩,
  ⟨194,195,11,.progression 16,3717909539,7878051⟩,
  ⟨195,196,11,.progression 16,2350937854,4891526⟩,
  ⟨196,197,11,.progression 16,5225168472,10719049⟩,
  ⟨197,198,11,.progression 16,3206962246,6506582⟩,
  ⟨198,199,11,.progression 16,4434191187,8923528⟩,
  ⟨199,200,11,.progression 16,3246672099,6491445⟩,
  ⟨200,201,11,.progression 15,3115240943,6173889⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1811 835 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 835 1811 57677611439 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨201,202,11,.progression 15,3273086667,6359721⟩,
  ⟨202,256,11,.progression 15,3134253943,5989458⟩,
  ⟨256,257,11,.progression 15,4089791685,7700526⟩,
  ⟨257,258,11,.progression 15,2880135467,5359912⟩,
  ⟨258,260,10,.progression 15,3738513160,6889263⟩,
  ⟨260,261,10,.progression 15,4046947452,7411310⟩,
  ⟨261,262,10,.progression 15,2959127964,5399309⟩,
  ⟨262,264,10,.progression 15,3041882044,5543406⟩,
  ⟨264,265,10,.progression 15,4785786792,8731957⟩,
  ⟨265,266,10,.progression 15,2977344849,5453734⟩,
  ⟨266,267,10,.progression 15,3416752094,6297675⟩,
  ⟨267,269,9,.progression 15,2720090299,5058969⟩,
  ⟨269,270,9,.progression 15,3652320799,6866769⟩,
  ⟨270,271,9,.progression 15,3648158295,6961287⟩,
  ⟨271,273,9,.progression 15,3498613441,6777593⟩,
  ⟨273,274,9,.progression 15,3642480776,7192628⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3942 1811 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1811 3942 55609279244 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨274,275,8,.progression 15,3336458992,6728622⟩,
  ⟨275,277,8,.progression 15,3332689305,6873277⟩,
  ⟨277,278,8,.progression 15,3315363126,7014681⟩,
  ⟨278,279,8,.progression 15,3298590594,7166134⟩,
  ⟨279,281,8,.progression 15,3632405986,8129328⟩,
  ⟨281,282,8,.progression 15,3017825502,6948720⟩,
  ⟨282,283,7,.progression 15,3546946246,8439738⟩,
  ⟨283,284,7,.progression 15,3289205767,8085597⟩,
  ⟨284,286,7,.progression 15,3355385998,8524889⟩,
  ⟨286,287,7,.progression 15,3688725314,9726912⟩,
  ⟨287,288,7,.progression 15,3152556924,8635118⟩,
  ⟨288,290,7,.progression 15,3552500961,10094997⟩,
  ⟨290,291,7,.progression 15,2807708290,8283900⟩,
  ⟨291,320,7,.progression 15,3746801638,11494867⟩,
  ⟨320,322,6,.progression 15,3112715964,9957758⟩,
  ⟨322,323,6,.progression 15,3131607344,10426500⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 8595 3942 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3942 8595 53454018989 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨323,325,6,.progression 15,3708330052,12880468⟩,
  ⟨325,326,6,.progression 15,3606756794,13106939⟩,
  ⟨326,327,6,.progression 15,3387958756,12847998⟩,
  ⟨327,328,6,.progression 15,3183011801,12596241⟩,
  ⟨328,330,5,.progression 15,3225691888,13338593⟩,
  ⟨330,331,5,.progression 15,3254020984,14087525⟩,
  ⟨331,332,5,.progression 15,3164841883,14348717⟩,
  ⟨332,334,5,.progression 15,3604608391,17092379⟩,
  ⟨334,335,5,.progression 15,3350210479,16624294⟩,
  ⟨335,336,5,.progression 15,3254073332,16905508⟩,
  ⟨336,340,5,.progression 14,3159389710,17166277⟩,
  ⟨340,341,5,.progression 14,3598240867,20401611⟩,
  ⟨341,345,5,.progression 14,3446485214,20411819⟩,
  ⟨345,349,5,.progression 14,3098336844,19184957⟩,
  ⟨349,352,4,.progression 14,3354915802,21703675⟩,
  ⟨352,384,4,.geometry,3397017923,21624003⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 18749 8595 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 8595 18749 54058211724 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨384,389,4,.geometry,3103068718,18676776⟩,
  ⟨389,394,4,.geometry,3415328510,19525177⟩,
  ⟨394,398,4,.geometry,3459129188,18703056⟩,
  ⟨398,402,4,.geometry,3467740338,17761884⟩,
  ⟨402,407,4,.geometry,3408519571,16519142⟩,
  ⟨407,411,4,.geometry,3156684521,14509261⟩,
  ⟨411,418,4,.geometry,3377492131,14680085⟩,
  ⟨418,452,4,.geometry,3215454269,13242798⟩,
  ⟨452,458,3,.geometry,3557182922,13849455⟩,
  ⟨458,463,3,.geometry,3211453407,11847919⟩,
  ⟨463,470,3,.geometry,3281546173,11477821⟩,
  ⟨470,475,3,.geometry,3688520992,12212806⟩,
  ⟨475,482,3,.geometry,3321859563,10417264⟩,
  ⟨482,516,3,.geometry,3381628977,10035474⟩,
  ⟨516,522,3,.geometry,3300018559,9278556⟩,
  ⟨522,528,3,.geometry,3330466104,8866651⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 40917 18749 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 18749 40917 53897698068 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨528,533,3,.geometry,3669250388,9233960⟩,
  ⟨533,540,3,.geometry,3229642683,7687122⟩,
  ⟨540,546,2,.geometry,3305828666,7457003⟩,
  ⟨546,581,2,.geometry,3458833767,7395869⟩,
  ⟨581,589,2,.geometry,3459324178,7010913⟩,
  ⟨589,596,2,.geometry,3382167518,6493781⟩,
  ⟨596,604,2,.geometry,3511290485,6386006⟩,
  ⟨604,611,2,.geometry,3456953680,5960180⟩,
  ⟨611,647,1,.geometry,3322073199,5418990⟩,
  ⟨647,654,1,.geometry,3385746039,5234785⟩,
  ⟨654,662,1,.geometry,3336142475,4889166⟩,
  ⟨662,674,1,.geometry,3547465130,4921733⟩,
  ⟨674,716,1,.geometry,3419250449,4489612⟩,
  ⟨716,728,1,.geometry,3508742000,4358827⟩,
  ⟨728,769,1,.geometry,3452091044,4059161⟩,
  ⟨769,782,1,.geometry,3411489418,3792370⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 89305 40917 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 40917 89305 54951080597 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨782,795,1,.geometry,3567013812,3749651⟩,
  ⟨795,837,1,.geometry,3466734768,3446180⟩,
  ⟨837,852,1,.geometry,3492015285,3280037⟩,
  ⟨852,866,1,.geometry,3510043730,3113099⟩,
  ⟨866,910,0,.geometry,3496445416,2937642⟩,
  ⟨910,924,0,.geometry,3485605407,2773953⟩,
  ⟨924,968,0,.geometry,3602562328,2715623⟩,
  ⟨968,981,0,.geometry,3537068910,2523397⟩,
  ⟨981,1024,0,.geometry,3592650742,2425174⟩,
  ⟨1024,1037,0,.geometry,3482141021,2225268⟩,
  ⟨1037,1051,0,.geometry,3665305641,2214481⟩,
  ⟨1051,1097,0,.geometry,3521947355,2012399⟩,
  ⟨1097,1155,0,.geometry,3509276556,1895886⟩,
  ⟨1155,1182,0,.geometry,3640748908,1857547⟩,
  ⟨1182,1238,0,.geometry,3620092507,1744864⟩,
  ⟨1238,1291,0,.geometry,3659566491,1666393⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 194929 89305 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 89305 194929 56889800471 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1291,1345,0,.geometry,3612389421,1552460⟩,
  ⟨1345,1372,0,.geometry,3740909613,1516853⟩,
  ⟨1372,1377,17,.geometry,3670408571,1405164⟩,
  ⟨1377,1410,17,.geometry,3651310147,1324807⟩,
  ⟨1410,1415,17,.geometry,3744455734,1285406⟩,
  ⟨1415,1420,17,.geometry,3656586410,1188610⟩,
  ⟨1420,1425,17,.geometry,3761390119,1156781⟩,
  ⟨1425,1429,17,.geometry,3682544280,1071531⟩,
  ⟨1429,1433,17,.geometry,3682739593,1013226⟩,
  ⟨1433,1439,17,.geometry,3813304089,991744⟩,
  ⟨1439,1443,17,.geometry,3835430737,942739⟩,
  ⟨1443,1476,17,.geometry,3797477745,881418⟩,
  ⟨1476,1480,17,.geometry,3797951145,832506⟩,
  ⟨1480,1485,17,.geometry,3768924252,779635⟩,
  ⟨1485,1490,17,.geometry,3812280580,744663⟩,
  ⟨1490,1495,17,.geometry,3902064004,718585⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 425493 194929 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 194929 425493 59947572568 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1495,1499,17,.geometry,3920507509,680760⟩,
  ⟨1499,1539,17,.geometry,3864297944,632249⟩,
  ⟨1539,1543,17,.geometry,2933873091,455762⟩,
  ⟨1543,1544,17,.off,1031914335,0⟩,
  ⟨1544,1549,17,.off,3994656769,0⟩,
  ⟨1549,1554,17,.off,4019911485,0⟩,
  ⟨1554,1600,17,.off,4017204412,0⟩,
  ⟨1600,1605,17,.off,4111755434,0⟩,
  ⟨1605,1610,17,.off,4106802841,0⟩,
  ⟨1610,1615,17,.off,4142288858,0⟩,
  ⟨1615,1666,17,.off,4218272844,0⟩,
  ⟨1666,1671,17,.off,4278277173,0⟩,
  ⟨1671,1676,17,.off,4285251533,0⟩,
  ⟨1676,1729,16,.off,4389284973,0⟩,
  ⟨1729,1734,16,.off,4385274509,0⟩,
  ⟨1734,1739,16,.off,4425236340,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 884559 425493 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 425493 884559 62126578821 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1739,1795,16,.off,4438806541,0⟩,
  ⟨1795,1800,16,.off,4461202566,0⟩,
  ⟨1800,1856,16,.off,4501591205,0⟩,
  ⟨1856,1861,16,.off,4505558562,0⟩,
  ⟨1861,1920,16,.off,4612796651,0⟩,
  ⟨1920,1925,16,.off,4671300895,0⟩,
  ⟨1925,1985,16,.off,4625184984,0⟩,
  ⟨1985,1991,16,.off,4731975700,0⟩,
  ⟨1991,2051,16,.off,4747586030,0⟩,
  ⟨2051,2058,16,.off,4840120078,0⟩,
  ⟨2058,2122,16,.off,4916757873,0⟩,
  ⟨2122,3524,16,.off,4807864206,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1587383 884559 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 884559 1587383 55860745291 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M89_388 (atoms : Atoms) : Ideal.Paid params 89 388 141172870715 [] :=
  Ideal.Paid.append (o := params) (a := 89) (b := 182) (c := 388)
    (x := 76263437289) (y := 64909433426) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M47_388 (atoms : Atoms) : Ideal.Paid params 47 388 214864835054 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 89) (c := 388)
    (x := 73691964339) (y := 141172870715) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M89_388 atoms)

private theorem M388_1811 (atoms : Atoms) : Ideal.Paid params 388 1811 120312029348 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 835) (c := 1811)
    (x := 62634417909) (y := 57677611439) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1811_8595 (atoms : Atoms) : Ideal.Paid params 1811 8595 109063298233 [] :=
  Ideal.Paid.append (o := params) (a := 1811) (b := 3942) (c := 8595)
    (x := 55609279244) (y := 53454018989) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M388_8595 (atoms : Atoms) : Ideal.Paid params 388 8595 229375327581 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 1811) (c := 8595)
    (x := 120312029348) (y := 109063298233) (xs := []) (ys := [])
    (by decide) (by decide) (M388_1811 atoms) (M1811_8595 atoms)

private theorem M47_8595 (atoms : Atoms) : Ideal.Paid params 47 8595 444240162635 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 388) (c := 8595)
    (x := 214864835054) (y := 229375327581) (xs := []) (ys := [])
    (by decide) (by decide) (M47_388 atoms) (M388_8595 atoms)

private theorem M18749_89305 (atoms : Atoms) : Ideal.Paid params 18749 89305 108848778665 [] :=
  Ideal.Paid.append (o := params) (a := 18749) (b := 40917) (c := 89305)
    (x := 53897698068) (y := 54951080597) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M8595_89305 (atoms : Atoms) : Ideal.Paid params 8595 89305 162906990389 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 18749) (c := 89305)
    (x := 54058211724) (y := 108848778665) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M18749_89305 atoms)

private theorem M89305_425493 (atoms : Atoms) : Ideal.Paid params 89305 425493 116837373039 [] :=
  Ideal.Paid.append (o := params) (a := 89305) (b := 194929) (c := 425493)
    (x := 56889800471) (y := 59947572568) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M425493_1587383 (atoms : Atoms) : Ideal.Paid params 425493 1587383 117987324112 [] :=
  Ideal.Paid.append (o := params) (a := 425493) (b := 884559) (c := 1587383)
    (x := 62126578821) (y := 55860745291) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M89305_1587383 (atoms : Atoms) : Ideal.Paid params 89305 1587383 234824697151 [] :=
  Ideal.Paid.append (o := params) (a := 89305) (b := 425493) (c := 1587383)
    (x := 116837373039) (y := 117987324112) (xs := []) (ys := [])
    (by decide) (by decide) (M89305_425493 atoms) (M425493_1587383 atoms)

private theorem M8595_1587383 (atoms : Atoms) : Ideal.Paid params 8595 1587383 397731687540 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 89305) (c := 1587383)
    (x := 162906990389) (y := 234824697151) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_89305 atoms) (M89305_1587383 atoms)

private theorem M47_1587383 (atoms : Atoms) : Ideal.Paid params 47 1587383 841971850175 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 8595) (c := 1587383)
    (x := 444240162635) (y := 397731687540) (xs := []) (ys := [])
    (by decide) (by decide) (M47_8595 atoms) (M8595_1587383 atoms)

private theorem budget : ticks 157336818343 ≤ params.sharpMainLo - ticks 841971850175 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 157336818343 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 841971850175) (amount := 157336818343)
    valid logRange (M47_1587383 atoms) budget

end Ideal.G570
