import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G259 and Blocks.VerifiedGroups.V259. -/
namespace Ideal.G259

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1310000000000000,1324410000000000,29,207731⟩
def heads : Array DesignQuote := #[
  ⟨1,4,12502991538874361598,4171886584580629036,6501587694520694889051339⟩,
  ⟨1,5,24222859624383579881,6608224550641495074,6039465039763096477819748⟩,
  ⟨2,5,31177032300520363884,7473261401512544139,5927918192062986516487985⟩,
  ⟨2,6,56813868285107899356,11741643394299516464,5578338339002820476957192⟩,
  ⟨2,7,91626803792627212524,17227510005519713699,5297479311757900752889717⟩,
  ⟨2,8,137148968881060896108,24032582700303613781,5089415467590000841249788⟩,
  ⟨3,8,206922535038585892203,31338817663455124424,5021796227256641434224946⟩,
  ⟨4,8,306203322430505965040,40422617083730750419,5005687425860555478634895⟩,
  ⟨5,8,415432760580227486924,49222923654193199373,5000934009055153065509962⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17918004737,656386147⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16727662959,577194297⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13949498450,412918028⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,7,.progression 5,12559476058,341672797⟩,
  ⟨22,24,7,.progression 5,11963766590,313385226⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 4,10927775412,267311769⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86615052470 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9672683355,214927648⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8677314771,177897759⟩,
  ⟨35,66,7,.progression 3,8392095615,167794555⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 3,7633479542,141716991⟩,
  ⟨70,72,7,.progression 3,7198587485,127860503⟩,
  ⟨72,75,7,.progression 3,7001410937,121881157⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 2,6466662188,105855230⟩,
  ⟨79,80,7,.progression 2,6154603096,96859159⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5736846603,85434835⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68173911429 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5263183667,73294761⟩,
  ⟨84,85,7,.progression 1,10013383852,134359320⟩,
  ⟨85,86,7,.progression 1,9458441334,121797820⟩,
  ⟨86,87,7,.progression 1,4520351453,56408256⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,6,.progression 0,7921021003,89414348⟩,
  ⟨90,91,6,.progression 0,3729312655,40258427⟩,
  ⟨91,92,6,.progression 0,3675031261,39247413⟩,
  ⟨92,93,6,.progression 0,6814807594,69054658⟩,
  ⟨93,94,6,.progression 0,3256216340,32018346⟩,
  ⟨94,95,6,.progression 0,3137389448,30131861⟩,
  ⟨95,96,6,.progression 12,6018854427,56056410⟩,
  ⟨96,97,6,.progression 12,5685779407,50668979⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10507157739,88340448⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80881981227 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2429139136,19336759⟩,
  ⟨129,130,6,.progression 12,6801749350,51778884⟩,
  ⟨130,131,6,.progression 12,6481517705,47904344⟩,
  ⟨131,132,6,.progression 12,2047253904,14669051⟩,
  ⟨132,133,6,.progression 12,3955682248,27823462⟩,
  ⟨133,134,6,.progression 12,5669670924,38970833⟩,
  ⟨134,135,6,.progression 12,3652054274,24694869⟩,
  ⟨135,136,6,.progression 12,1758461648,11693045⟩,
  ⟨136,137,6,.progression 12,6616623338,42961390⟩,
  ⟨137,138,6,.progression 11,1561287466,9766277⟩,
  ⟨138,139,6,.progression 11,4506910157,27534688⟩,
  ⟨139,140,6,.progression 11,4319661646,25746530⟩,
  ⟨140,141,6,.progression 11,4112356895,23861923⟩,
  ⟨141,142,6,.progression 11,3937338391,22347864⟩,
  ⟨142,143,6,.progression 11,3747846506,20789291⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62007432798 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4773662568,25973780⟩,
  ⟨144,145,6,.progression 11,5679700314,30337160⟩,
  ⟨145,146,6,.progression 11,3229854258,16955473⟩,
  ⟨146,147,6,.progression 11,3119108751,16218904⟩,
  ⟨147,148,6,.progression 11,2979285749,15329231⟩,
  ⟨148,149,6,.progression 11,2839000190,14483757⟩,
  ⟨149,150,6,.progression 11,4546310274,23077192⟩,
  ⟨150,151,5,.progression 11,5196910103,26302830⟩,
  ⟨151,152,5,.progression 10,4112014012,20438580⟩,
  ⟨152,153,5,.progression 10,3949000374,19356542⟩,
  ⟨153,154,5,.progression 10,3011115279,14550210⟩,
  ⟨154,155,5,.progression 10,4302599581,20545276⟩,
  ⟨155,156,5,.progression 10,2758745955,13072713⟩,
  ⟨156,157,5,.progression 10,4578481463,21533073⟩,
  ⟨157,158,5,.progression 10,3133773120,14684484⟩,
  ⟨158,159,5,.progression 10,3612923889,16904492⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62132249577 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3442735073,16121458⟩,
  ⟨160,161,5,.progression 10,3834394658,18017621⟩,
  ⟨161,162,5,.progression 10,4704832045,22243103⟩,
  ⟨162,163,5,.progression 10,3988402869,19024469⟩,
  ⟨163,192,5,.progression 10,2867740083,13818557⟩,
  ⟨192,193,5,.progression 10,3648558430,17824422⟩,
  ⟨193,194,5,.progression 10,3494174989,17326795⟩,
  ⟨194,195,5,.progression 10,3789733288,19061641⟩,
  ⟨195,196,5,.progression 10,2399439885,12345178⟩,
  ⟨196,197,5,.progression 10,5339639695,28118633⟩,
  ⟨197,198,5,.progression 10,3281331132,17703145⟩,
  ⟨198,199,5,.progression 10,4542657062,25119149⟩,
  ⟨199,200,5,.progression 10,3330997649,18975645⟩,
  ⟨200,201,5,.progression 10,3200299753,18719672⟩,
  ⟨201,202,5,.progression 10,3367532635,20315696⟩,
  ⟨202,256,5,.progression 10,3229519891,20087696⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 58766812017 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4220819733,27116703⟩,
  ⟨257,258,4,.progression 10,2976783546,19724003⟩,
  ⟨258,260,4,.progression 10,3868847646,26673744⟩,
  ⟨260,261,4,.progression 10,4194550420,30034766⟩,
  ⟨261,262,4,.progression 10,3071944212,22846240⟩,
  ⟨262,264,4,.progression 10,3163340252,24492886⟩,
  ⟨264,265,4,.progression 10,4985309388,40103706⟩,
  ⟨265,266,4,.progression 10,3107484039,26081571⟩,
  ⟨266,267,4,.progression 10,3572967247,31238885⟩,
  ⟨267,269,4,.progression 10,2850823099,26000569⟩,
  ⟨269,270,4,.progression 10,3838150563,36381086⟩,
  ⟨270,271,4,.progression 10,3846090442,38112624⟩,
  ⟨271,273,3,.progression 10,3692688895,38130222⟩,
  ⟨273,274,3,.progression 10,3847639185,41638379⟩,
  ⟨274,275,3,.progression 10,3529620106,39959232⟩,
  ⟨275,277,3,.progression 10,3531623245,41768106⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 58808984740 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 10,3519860111,43602784⟩,
  ⟨278,279,3,.progression 9,3508690099,45414490⟩,
  ⟨279,281,3,.progression 9,3871869006,52397372⟩,
  ⟨281,282,3,.progression 9,3223169003,45430478⟩,
  ⟨282,283,3,.progression 9,3800071950,55966664⟩,
  ⟨283,284,2,.progression 9,3532284207,54288111⟩,
  ⟨284,286,2,.geometry,3605246977,55882092⟩,
  ⟨286,287,2,.geometry,3965791996,58146231⟩,
  ⟨287,288,2,.geometry,3391475764,47041797⟩,
  ⟨288,290,2,.geometry,3824099215,50323225⟩,
  ⟨290,291,2,.geometry,3024325952,37747281⟩,
  ⟨291,320,1,.geometry,4038639875,47743239⟩,
  ⟨320,322,1,.geometry,3358128139,37564988⟩,
  ⟨322,323,1,.geometry,3382283815,35921865⟩,
  ⟨323,325,1,.geometry,4010065166,40327289⟩,
  ⟨325,326,1,.geometry,3905495715,37064505⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 58706359401 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3673417619,33014690⟩,
  ⟨327,328,1,.geometry,3455919641,29417832⟩,
  ⟨328,330,1,.geometry,3511564317,28308037⟩,
  ⟨330,331,1,.geometry,3553204307,27067271⟩,
  ⟨331,332,1,.geometry,3466830356,24945494⟩,
  ⟨332,334,1,.geometry,3961245117,26962648⟩,
  ⟨334,335,1,.geometry,3694110673,23764073⟩,
  ⟨335,336,0,.geometry,3593564616,21873724⟩,
  ⟨336,340,0,.geometry,3489629125,20109840⟩,
  ⟨340,341,0,.geometry,3975085335,21718073⟩,
  ⟨341,345,0,.geometry,3808194552,19701163⟩,
  ⟨345,349,0,.geometry,3424242932,16753069⟩,
  ⟨349,352,0,.geometry,3711739356,17204171⟩,
  ⟨352,384,0,.geometry,3766335650,16532052⟩,
  ⟨384,389,0,.geometry,3448593796,14278830⟩,
  ⟨389,394,0,.geometry,3804209443,14927453⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 58694465255 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3862791410,14298923⟩,
  ⟨398,402,0,.geometry,3882311082,13579376⟩,
  ⟨402,407,0,.geometry,3826339827,12629272⟩,
  ⟨407,411,0,.geometry,3553135628,11092672⟩,
  ⟨411,418,0,.geometry,3812791587,11223272⟩,
  ⟨418,452,0,.geometry,3640430110,10124433⟩,
  ⟨452,458,12,.geometry,4022617850,10588238⟩,
  ⟨458,463,12,.geometry,3635391039,9058017⟩,
  ⟨463,470,12,.geometry,3718679480,8775069⟩,
  ⟨470,475,12,.geometry,4184615002,9336984⟩,
  ⟨475,482,12,.geometry,3773047738,7964251⟩,
  ⟨482,516,12,.geometry,3845677498,7672364⟩,
  ⟨516,522,12,.geometry,3757574277,7093684⟩,
  ⟨522,528,12,.geometry,3797228832,6778774⟩,
  ⟨528,533,12,.geometry,4189370683,7059592⟩,
  ⟨533,540,12,.geometry,3692760335,5876998⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 61347914297 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3791975823,5701068⟩,
  ⟨546,581,12,.geometry,3985293556,5654331⟩,
  ⟨581,589,12,.geometry,4004425923,5360025⟩,
  ⟨589,596,12,.geometry,3934144618,4964666⟩,
  ⟨596,604,12,.geometry,4104917486,4882270⟩,
  ⟨604,611,12,.geometry,4062107317,4556718⟩,
  ⟨611,647,12,.geometry,3925054363,4142965⟩,
  ⟨647,654,12,.geometry,4025993618,4002139⟩,
  ⟨654,662,12,.geometry,3993280076,3737905⟩,
  ⟨662,674,12,.geometry,4275865198,3762806⟩,
  ⟨674,716,12,.geometry,4151100905,3432440⟩,
  ⟨716,728,12,.geometry,4291581791,3332454⟩,
  ⟨728,769,12,.geometry,4254440063,3103353⟩,
  ⟨769,782,12,.geometry,4237976824,2899387⟩,
  ⟨782,795,12,.geometry,4467297815,2866730⟩,
  ⟨795,837,12,.geometry,4377925411,2634720⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 65948414764 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,11,.geometry,4421623564,2507702⟩,
  ⟨852,866,11,.geometry,4450882805,2380076⟩,
  ⟨866,898,11,.geometry,1073780610,553118⟩,
  ⟨898,910,11,.off,3380369334,0⟩,
  ⟨910,924,11,.off,4463621629,0⟩,
  ⟨924,968,11,.off,4637540844,0⟩,
  ⟨968,981,11,.off,4578180618,0⟩,
  ⟨981,1024,11,.off,4676489402,0⟩,
  ⟨1024,1037,11,.off,4558849911,0⟩,
  ⟨1037,1051,11,.off,4827887739,0⟩,
  ⟨1051,1097,11,.off,4667927317,0⟩,
  ⟨1097,1155,11,.off,4680968078,0⟩,
  ⟨1155,1182,11,.off,4888947275,0⟩,
  ⟨1182,1238,11,.off,4894456842,0⟩,
  ⟨1238,1291,11,.off,4982422925,0⟩,
  ⟨1291,1345,11,.off,4953942184,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 70143331973 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1354,11,.off,1579529097,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 207731 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 207731 1579529097 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149055892656 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68173911429) (y := 80881981227) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235670945126 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86615052470) (y := 149055892656) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 120899061594 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62132249577) (y := 58766812017) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 182906494392 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62007432798) (y := 120899061594) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 418577439518 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235670945126) (y := 182906494392) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 117400824656 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 58706359401) (y := 58694465255) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 176209809396 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 58808984740) (y := 117400824656) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 127296329061 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 61347914297) (y := 65948414764) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_207731 (atoms : Atoms) : Ideal.Paid params 98458 207731 71722861070 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 207731)
    (x := 70143331973) (y := 1579529097) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_207731 (atoms : Atoms) : Ideal.Paid params 20670 207731 199019190131 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 207731)
    (x := 127296329061) (y := 71722861070) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_207731 atoms)

private theorem M1996_207731 (atoms : Atoms) : Ideal.Paid params 1996 207731 375228999527 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 207731)
    (x := 176209809396) (y := 199019190131) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_207731 atoms)

private theorem M29_207731 (atoms : Atoms) : Ideal.Paid params 29 207731 793806439045 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 207731)
    (x := 418577439518) (y := 375228999527) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_207731 atoms)

private theorem budget : ticks 206087631724 ≤ params.sharpMainLo - ticks 793806439045 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 206087631724 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 793806439045) (amount := 206087631724)
    valid logRange (M29_207731 atoms) budget

end Ideal.G259
