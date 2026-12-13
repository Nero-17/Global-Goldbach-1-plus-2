import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G284 and Blocks.VerifiedGroups.V284. -/
namespace Ideal.G284

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1716100000000000,1736693200000000,29,237032⟩
def heads : Array DesignQuote := #[
  ⟨1,4,10923912024945349664,3644994249244926301,6501587644894804530293100⟩,
  ⟨1,5,21163606288314048271,5773632623147803209,6039464993664536561228149⟩,
  ⟨2,5,27239494601191405295,6529418832308824673,5927918146815851189384885⟩,
  ⟨2,6,49638498240959840372,10258721511531364919,5578338296423988997268942⟩,
  ⟨2,7,80054695397230847358,15051745445577842811,5297479271322834757449295⟩,
  ⟨2,8,119827587573831624559,20997365091581333010,5089415428743062854449441⟩,
  ⟨3,8,180789028520264194069,27380852246469202877,5021796188925833532042830⟩,
  ⟨4,8,267531046741826257914,35317404685496595993,5005687387652704252491601⟩,
  ⟨5,8,362965241804345725928,43006268270495624048,5000933970883584137214189⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17910739279,652646411⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16720352449,573412318⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13942877621,409024347⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,7,.progression 5,12553760121,337714351⟩,
  ⟨22,24,7,.progression 5,11958024678,309396887⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 5,10921985133,263379691⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86553313286 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9666828023,212059285⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8671401625,174981427⟩,
  ⟨35,66,7,.progression 4,8386164040,165137775⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 3,7627497711,139761714⟩,
  ⟨70,72,7,.progression 3,7192575052,125887722⟩,
  ⟨72,75,7,.progression 3,6995383290,119899851⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6460592452,104444236⟩,
  ⟨79,80,7,.progression 2,6148507052,95636278⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 2,5730712938,84241895⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68101712366 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5257004477,72229080⟩,
  ⟨84,85,7,.progression 1,10000972386,132210889⟩,
  ⟨85,86,7,.progression 1,9445970012,119630071⟩,
  ⟨86,87,7,.progression 1,4514091930,55316703⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 0,7911801012,88078201⟩,
  ⟨90,91,6,.progression 0,3724766136,39583940⟩,
  ⟨91,92,6,.progression 0,3670478453,38571325⟩,
  ⟨92,93,6,.progression 0,6805640829,67686317⟩,
  ⟨93,94,6,.progression 0,3251614434,31329307⟩,
  ⟨94,95,6,.progression 0,3132772271,29438816⟩,
  ⟨95,96,6,.progression 0,6009585841,54968147⟩,
  ⟨96,97,6,.progression 12,5676464680,49894628⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10488398280,86771581⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80755269746 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2424417198,18939563⟩,
  ⟨129,130,6,.progression 12,6787499303,50574135⟩,
  ⟨130,131,6,.progression 12,6467208588,46690391⟩,
  ⟨131,132,6,.progression 12,2042462210,14260970⟩,
  ⟨132,133,6,.progression 12,3946070388,27002875⟩,
  ⟨133,134,6,.progression 12,5655197139,37731225⟩,
  ⟨134,135,6,.progression 12,3642376807,23864067⟩,
  ⟨135,136,6,.progression 12,1753607431,11275233⟩,
  ⟨136,137,6,.progression 12,6597106137,41274453⟩,
  ⟨137,138,6,.progression 12,1556384484,9517267⟩,
  ⟨138,139,6,.progression 11,4492153565,26818938⟩,
  ⟨139,140,6,.progression 11,4304852544,25025863⟩,
  ⟨140,141,6,.progression 11,4097486993,23135554⟩,
  ⟨141,142,6,.progression 11,3922414568,21616443⟩,
  ⟨142,143,6,.progression 11,3732861553,20052135⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61819878020 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4753606853,24983798⟩,
  ⟨144,145,6,.progression 11,5654528423,29090086⟩,
  ⟨145,146,6,.progression 11,3214684460,16200967⟩,
  ⟨146,147,6,.progression 11,3103895184,15460298⟩,
  ⟨147,148,6,.progression 11,2964014851,14565244⟩,
  ⟨148,149,6,.progression 11,2823668850,13714093⟩,
  ⟨149,150,6,.progression 11,4520674354,21786567⟩,
  ⟨150,151,6,.progression 11,5169228062,24742749⟩,
  ⟨151,152,6,.progression 11,4091951301,19502986⟩,
  ⟨152,153,5,.progression 10,3930477168,18527935⟩,
  ⟨153,154,5,.progression 10,2996235525,13882325⟩,
  ⟨154,155,5,.progression 10,4280186946,19535848⟩,
  ⟨155,156,5,.progression 10,2743754298,12395686⟩,
  ⟨156,157,5,.progression 10,4552127152,20338552⟩,
  ⟨157,158,5,.progression 10,3114880016,13825649⟩,
  ⟨158,159,5,.progression 10,3590174736,15867564⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61798508526 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3419892448,15076886⟩,
  ⟨160,161,5,.progression 10,3807639692,16790347⟩,
  ⟨161,162,5,.progression 10,4670296212,20654009⟩,
  ⟨162,163,5,.progression 10,3957580733,17601828⟩,
  ⟨163,192,5,.progression 10,2844540724,12744809⟩,
  ⟨192,193,5,.progression 10,3617502942,16382694⟩,
  ⟨193,194,5,.progression 10,3463005593,15875749⟩,
  ⟨194,195,5,.progression 10,3754558976,17420322⟩,
  ⟨195,196,5,.progression 10,2375887638,11242558⟩,
  ⟨196,197,5,.progression 10,5284463420,25527761⟩,
  ⟨197,198,5,.progression 10,3245724876,16026470⟩,
  ⟨198,199,5,.progression 10,4491040067,22682084⟩,
  ⟨199,200,5,.progression 10,3291130466,17087732⟩,
  ⟨200,201,5,.progression 10,3160296456,16820619⟩,
  ⟨201,202,5,.progression 10,3323362249,18213084⟩,
  ⟨202,256,5,.progression 10,3185191269,17972129⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 58170232842 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4160151476,24213814⟩,
  ⟨257,258,5,.progression 10,2932328800,17583011⟩,
  ⟨258,260,5,.progression 10,3816059305,23734446⟩,
  ⟨260,261,5,.progression 10,4142563377,26682785⟩,
  ⟨261,262,4,.progression 10,3034799757,20267395⟩,
  ⟨262,264,4,.progression 10,3123185666,21698201⟩,
  ⟨264,265,4,.progression 10,4919106727,35485655⟩,
  ⟨265,266,4,.progression 10,3064141058,23050676⟩,
  ⟨266,267,4,.progression 10,3520764750,27579993⟩,
  ⟨267,269,4,.progression 10,2807158169,22932881⟩,
  ⟨269,270,4,.progression 10,3776813189,32062729⟩,
  ⟨270,271,4,.progression 10,3781584621,33560328⟩,
  ⟨271,273,4,.progression 10,3634597076,33552966⟩,
  ⟨273,274,4,.progression 10,3793845359,36614492⟩,
  ⟨274,275,3,.progression 10,3484796956,35116670⟩,
  ⟨275,277,3,.progression 10,3484682961,36686772⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 57927402061 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 10,3470778527,38278621⟩,
  ⟨278,279,3,.progression 10,3457458901,39887581⟩,
  ⟨279,281,3,.progression 10,3812528423,46135148⟩,
  ⟨281,282,3,.progression 9,3171561081,39976660⟩,
  ⟨282,283,3,.progression 9,3736317187,49214462⟩,
  ⟨283,284,3,.progression 9,3473358643,47710339⟩,
  ⟨284,286,3,.progression 9,3552150350,50844092⟩,
  ⟨286,287,3,.geometry,3916223832,58598805⟩,
  ⟨287,288,2,.geometry,3349875491,47407941⟩,
  ⟨288,290,2,.geometry,3774978005,50714909⟩,
  ⟨290,291,2,.geometry,2983652557,38041082⟩,
  ⟨291,320,2,.geometry,3981759599,48114843⟩,
  ⟨320,322,2,.geometry,3311515076,37857371⟩,
  ⟨322,323,2,.geometry,3336003629,36201458⟩,
  ⟨323,325,1,.geometry,3954745344,40641171⟩,
  ⟨325,326,1,.geometry,3848883128,37352991⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 57838767247 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3617663277,33271655⟩,
  ⟨327,328,1,.geometry,3401033153,29646802⟩,
  ⟨328,330,1,.geometry,3453233587,28528368⟩,
  ⟨330,331,1,.geometry,3491397596,27277945⟩,
  ⟨331,332,1,.geometry,3403699489,25139654⟩,
  ⟨332,334,1,.geometry,3885864816,27172507⟩,
  ⟨334,335,1,.geometry,3620644315,23949036⟩,
  ⟨335,336,1,.geometry,3525982759,22043975⟩,
  ⟨336,340,1,.geometry,3432843843,20266361⟩,
  ⟨340,341,1,.geometry,3920572676,21887111⟩,
  ⟨341,345,0,.geometry,3753476974,19854503⟩,
  ⟨345,349,0,.geometry,3372660497,16883463⟩,
  ⟨349,352,0,.geometry,3653238831,17338076⟩,
  ⟨352,384,0,.geometry,3704240903,16660726⟩,
  ⟨384,389,0,.geometry,3388962068,14389966⟩,
  ⟨389,394,0,.geometry,3735519964,15043637⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 57720388533 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3789737309,14410215⟩,
  ⟨398,402,0,.geometry,3805556019,13685068⟩,
  ⟨402,407,0,.geometry,3747228879,12727568⟩,
  ⟨407,411,0,.geometry,3476500415,11179008⟩,
  ⟨411,418,0,.geometry,3726857400,11310624⟩,
  ⟨418,452,0,.geometry,3554881210,10203232⟩,
  ⟨452,458,0,.geometry,3941596641,10670647⟩,
  ⟨458,463,0,.geometry,3574851715,9128516⟩,
  ⟨463,470,12,.geometry,3663344602,8843366⟩,
  ⟨470,475,12,.geometry,4119347223,9409654⟩,
  ⟨475,482,12,.geometry,3711424841,8026236⟩,
  ⟨482,516,12,.geometry,3779896361,7732078⟩,
  ⟨516,522,12,.geometry,3690362697,7148893⟩,
  ⟨522,528,12,.geometry,3726208931,6831531⟩,
  ⟨528,533,12,.geometry,4107378347,7114535⟩,
  ⟨533,540,12,.geometry,3617212959,5922736⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 60186729456 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3710954350,5745437⟩,
  ⟨546,581,12,.geometry,3896351271,5698336⟩,
  ⟨581,589,12,.geometry,3911125196,5401739⟩,
  ⟨589,596,12,.geometry,3838471889,5003303⟩,
  ⟨596,604,12,.geometry,4000780190,4920265⟩,
  ⟨604,611,12,.geometry,3954739725,4592179⟩,
  ⟨611,647,12,.geometry,3816871960,4175206⟩,
  ⟨647,654,12,.geometry,3910446630,4033283⟩,
  ⟨654,662,12,.geometry,3874020719,3766992⟩,
  ⟨662,674,12,.geometry,4142955016,3792087⟩,
  ⟨674,716,12,.geometry,4016870694,3459149⟩,
  ⟨716,728,12,.geometry,4147292979,3358384⟩,
  ⟨728,769,12,.geometry,4105872511,3127500⟩,
  ⟨769,782,12,.geometry,4084256704,2921946⟩,
  ⟨782,795,12,.geometry,4299149052,2889034⟩,
  ⟨795,837,12,.geometry,4207064682,2655219⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 63982763627 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,4268069712,2527211⟩,
  ⟨852,866,12,.geometry,4321918094,2398591⟩,
  ⟨866,910,11,.geometry,4344869604,2263407⟩,
  ⟨910,924,11,.geometry,4348610066,2137290⟩,
  ⟨924,926,11,.geometry,441464166,209946⟩,
  ⟨926,968,11,.off,4071167122,0⟩,
  ⟨968,981,11,.off,4450028281,0⟩,
  ⟨981,1024,11,.off,4540126174,0⟩,
  ⟨1024,1037,11,.off,4420523712,0⟩,
  ⟨1037,1051,11,.off,4675419330,0⟩,
  ⟨1051,1097,11,.off,4514645403,0⟩,
  ⟨1097,1155,11,.off,4521236967,0⟩,
  ⟨1155,1182,11,.off,4715583073,0⟩,
  ⟨1182,1238,11,.off,4714281032,0⟩,
  ⟨1238,1291,11,.off,4792174384,0⟩,
  ⟨1291,1345,11,.off,4757771210,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 67907424775 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4956351557,0⟩,
  ⟨1372,1377,11,.off,4901100496,0⟩,
  ⟨1377,1410,11,.off,4927380748,0⟩,
  ⟨1410,1411,11,.off,32238527,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 237032 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 237032 14817071328 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148856982112 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68101712366) (y := 80755269746) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235410295398 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86553313286) (y := 148856982112) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 119968741368 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61798508526) (y := 58170232842) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 181788619388 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61819878020) (y := 119968741368) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 417198914786 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235410295398) (y := 181788619388) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 115559155780 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 57838767247) (y := 57720388533) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 173486557841 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 57927402061) (y := 115559155780) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 124169493083 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 60186729456) (y := 63982763627) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_237032 (atoms : Atoms) : Ideal.Paid params 98458 237032 82724496103 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 237032)
    (x := 67907424775) (y := 14817071328) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_237032 (atoms : Atoms) : Ideal.Paid params 20670 237032 206893989186 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 237032)
    (x := 124169493083) (y := 82724496103) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_237032 atoms)

private theorem M1996_237032 (atoms : Atoms) : Ideal.Paid params 1996 237032 380380547027 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 237032)
    (x := 173486557841) (y := 206893989186) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_237032 atoms)

private theorem M29_237032 (atoms : Atoms) : Ideal.Paid params 29 237032 797579461813 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 237032)
    (x := 417198914786) (y := 380380547027) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_237032 atoms)

private theorem budget : ticks 202327939215 ≤ params.sharpMainLo - ticks 797579461813 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 202327939215 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 797579461813) (amount := 202327939215)
    valid logRange (M29_237032 atoms) budget

end Ideal.G284
