import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G181 and Blocks.VerifiedGroups.V181. -/
namespace Ideal.G181

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨519021214551625,525768490340796,29,138166⟩
def heads : Array DesignQuote := #[
  ⟨1,4,19863577837956818863,6627894495788839691,6501587925842290887657687⟩,
  ⟨1,5,38483000855046945602,10498515297135340560,6039465254642716290250646⟩,
  ⟨1,6,65941881519338729664,15704282824339567010,5752630493208497574618689⟩,
  ⟨2,5,49531130381943135151,11872803132220165588,5927918402973853456393774⟩,
  ⟨2,6,90260517813530415899,18654000305815144779,5578338537475899396717327⟩,
  ⟨2,7,145568030540578330203,27369420627049288310,5297479500238226904327702⟩,
  ⟨2,8,217889362773155634345,38180669433261756774,5089415648667572040526491⟩,
  ⟨3,8,328738992319508887309,49788116931041637054,5021796405928370963887876⟩,
  ⟨4,8,486466887948307031280,64219588870144414639,5005687603959145980778811⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17946954745,673818222⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16755589863,594823278⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13975879501,431067687⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12586119821,357649075⟩,
  ⟨22,24,8,.progression 5,11990531428,328228248⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10954765705,280431052⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86875858625 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 4,9699976878,226103724⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 4,8704877784,187121915⟩,
  ⟨35,66,8,.progression 2,8419744533,176704620⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 3,7661362722,149009032⟩,
  ⟨70,72,8,.progression 1,7226613308,134253358⟩,
  ⟨72,75,8,.progression 1,7029507672,127767011⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 1,6493612095,111023955⟩,
  ⟨79,80,7,.progression 1,6180596350,101887738⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5761563523,90334131⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68482060349 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 0,5286458639,77839399⟩,
  ⟨84,85,7,.progression 0,10058378984,142502836⟩,
  ⟨85,86,7,.progression 0,9501758875,128968917⟩,
  ⟨86,87,7,.progression 0,4541381224,59645721⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 0,7963179715,95642540⟩,
  ⟨90,91,7,.progression 12,3750505396,43166269⟩,
  ⟨91,92,7,.progression 12,3696253318,42049093⟩,
  ⟨92,93,7,.progression 12,6857536743,73665151⟩,
  ⟨93,94,7,.progression 12,3277667254,34058964⟩,
  ⟨94,95,7,.progression 12,3158911549,31973057⟩,
  ⟨95,96,7,.progression 12,6062058194,59632373⟩,
  ⟨96,97,7,.progression 12,5729198251,54278468⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 12,10594601418,95653423⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81416965771 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 12,2451149560,21188208⟩,
  ⟨129,130,7,.progression 12,6868173254,57394589⟩,
  ⟨130,131,7,.progression 12,6548216949,53562959⟩,
  ⟨131,132,7,.progression 12,2069589480,16571246⟩,
  ⟨132,133,7,.progression 11,4000486121,31327772⟩,
  ⟨133,134,7,.progression 11,5737137743,43657372⟩,
  ⟨134,135,7,.progression 11,3697163958,27553499⟩,
  ⟨135,136,7,.progression 11,1781088665,12986772⟩,
  ⟨136,137,7,.progression 11,6707599084,47343480⟩,
  ⟨137,138,7,.progression 11,1584141790,10871463⟩,
  ⟨138,139,7,.progression 11,4575695223,30871019⟩,
  ⟨139,140,7,.progression 11,4388691478,29105782⟩,
  ⟨140,141,6,.progression 11,4181587174,27247752⟩,
  ⟨141,142,6,.progression 11,4004299476,25757245⟩,
  ⟨142,143,6,.progression 11,3812355203,24225404⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62867039720 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4856788065,30588391⟩,
  ⟨144,145,6,.progression 11,5779903441,36150156⟩,
  ⟨145,146,6,.progression 11,3287687920,20472455⟩,
  ⟨146,147,6,.progression 10,3175522199,19600251⟩,
  ⟨147,148,6,.progression 10,3033909447,18402336⟩,
  ⟨148,149,6,.progression 10,2891832959,17262714⟩,
  ⟨149,150,6,.progression 10,4632004768,27337604⟩,
  ⟨150,151,6,.progression 10,5299700938,30927457⟩,
  ⟨151,152,6,.progression 10,4198056338,24276477⟩,
  ⟨152,153,6,.progression 10,4035342804,23218936⟩,
  ⟨153,154,6,.progression 10,3080474444,17663430⟩,
  ⟨154,155,6,.progression 10,4407071848,25250532⟩,
  ⟨155,156,6,.progression 10,2828626734,16228544⟩,
  ⟨156,157,6,.progression 10,4701327106,27101105⟩,
  ⟨157,158,6,.progression 10,3221839753,18687778⟩,
  ⟨158,159,6,.progression 10,3718964767,21737935⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 63523959632 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3549211655,20990533⟩,
  ⟨160,161,6,.progression 10,3959107881,23738322⟩,
  ⟨161,162,6,.progression 10,4865814311,29650364⟩,
  ⟨162,163,6,.progression 10,4132074435,25655835⟩,
  ⟨163,192,6,.progression 10,2975879512,18823629⟩,
  ⟨192,193,6,.progression 10,3793317724,24544764⟩,
  ⟨193,194,6,.progression 10,3639465243,24090572⟩,
  ⟨194,195,6,.progression 10,3953691696,26712339⟩,
  ⟨195,196,6,.progression 10,2509224230,17484833⟩,
  ⟨196,197,5,.progression 10,5585859155,40195490⟩,
  ⟨197,198,5,.progression 10,3433535228,25518647⟩,
  ⟨198,199,5,.progression 10,4754596022,36479065⟩,
  ⟨199,200,5,.progression 10,3487474936,27775790⟩,
  ⟨200,201,5,.progression 10,3351539467,27571748⟩,
  ⟨201,202,5,.progression 10,3527779066,30116621⟩,
  ⟨202,256,5,.progression 10,3384246865,29949007⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 61332114985 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4424497558,40647964⟩,
  ⟨257,258,5,.progression 10,3121611031,29703826⟩,
  ⟨258,260,5,.progression 10,4067145981,40374720⟩,
  ⟨260,261,4,.progression 10,4413128046,45659388⟩,
  ⟨261,262,4,.progression 10,3231931944,34867034⟩,
  ⟨262,264,4,.progression 10,3327988156,37519775⟩,
  ⟨264,265,4,.progression 10,5244638791,61629871⟩,
  ⟨265,266,4,.progression 10,3269027206,40209511⟩,
  ⟨266,267,4,.progression 10,3758592620,48294111⟩,
  ⟨267,269,4,.progression 10,2998834668,40300010⟩,
  ⟨269,270,4,.progression 10,4037303678,56510287⟩,
  ⟨270,271,4,.progression 10,4045516427,59332286⟩,
  ⟨271,273,2,.progression 9,3889133548,59462105⟩,
  ⟨273,274,3,.progression 9,4050758970,64851916⟩,
  ⟨274,275,3,.progression 9,3714325782,62170126⟩,
  ⟨275,277,3,.progression 9,3714799457,64924287⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 62095691080 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 9,3700634310,67716846⟩,
  ⟨278,279,3,.geometry,3687096063,69437414⟩,
  ⟨279,281,1,.geometry,4066400422,72334936⟩,
  ⟨281,282,1,.geometry,3380546165,57128053⟩,
  ⟨282,283,1,.geometry,3979615607,63627844⟩,
  ⟨283,284,1,.geometry,3696879209,56068333⟩,
  ⟨284,286,1,.geometry,3777987686,54399395⟩,
  ⟨286,287,1,.geometry,4161767315,56603460⟩,
  ⟨287,288,1,.geometry,3564364699,45793657⟩,
  ⟨288,290,1,.geometry,4024925957,48988020⟩,
  ⟨290,291,1,.geometry,3188004851,36745748⟩,
  ⟨291,320,1,.geometry,4264139434,46476489⟩,
  ⟨320,322,1,.geometry,3554993524,36568294⟩,
  ⟨322,323,1,.geometry,3589757218,34968767⟩,
  ⟨323,325,0,.geometry,4261648850,39257305⟩,
  ⟨325,326,0,.geometry,4147882139,36081091⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 61868839101 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,0,.geometry,3898988962,32138728⟩,
  ⟨327,328,0,.geometry,3665797129,28637305⟩,
  ⟨328,330,0,.geometry,3722364624,27556956⟩,
  ⟨330,331,0,.geometry,3763837353,26349111⟩,
  ⟨331,332,0,.geometry,3669640131,24283631⟩,
  ⟨332,334,0,.geometry,4189878906,26247266⟩,
  ⟨334,335,0,.geometry,3904304826,23133557⟩,
  ⟨335,336,0,.geometry,3802635934,21293365⟩,
  ⟨336,340,0,.geometry,3702611598,19576281⟩,
  ⟨340,341,0,.geometry,4229158933,21141845⟩,
  ⟨341,345,0,.geometry,4063250157,19178450⟩,
  ⟨345,349,0,.geometry,3664684661,16308575⟩,
  ⟨349,352,0,.geometry,3984428452,16747710⟩,
  ⟨352,384,12,.geometry,4040242552,16093425⟩,
  ⟨384,389,12,.geometry,3694431174,13899986⟩,
  ⟨389,394,12,.geometry,4070203524,14531401⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 62413576508 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,12,.geometry,4126983156,13919549⟩,
  ⟨398,402,12,.geometry,4141901661,13219094⟩,
  ⟨402,407,12,.geometry,4076025843,12294199⟩,
  ⟨407,411,12,.geometry,3779353467,10798368⟩,
  ⟨411,418,12,.geometry,4048973289,10925505⟩,
  ⟨418,452,12,.geometry,3859727910,9855821⟩,
  ⟨452,458,12,.geometry,4276740040,10307323⟩,
  ⟨458,463,12,.geometry,3876150169,8817701⟩,
  ⟨463,470,12,.geometry,3976612500,8542263⟩,
  ⟨470,475,12,.geometry,4488848352,9089272⟩,
  ⟨475,482,12,.geometry,4060291165,7752959⟩,
  ⟨482,516,12,.geometry,4152303771,7468819⟩,
  ⟨516,522,12,.geometry,4070868285,6905493⟩,
  ⟨522,528,12,.geometry,4128274604,6598939⟩,
  ⟨528,533,12,.geometry,4571562376,6872311⟩,
  ⟨533,540,12,.geometry,4044910068,5721091⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 65828615363 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,4169642027,5549831⟩,
  ⟨546,581,12,.geometry,4399881115,5504337⟩,
  ⟨581,589,12,.geometry,4439329529,5217840⟩,
  ⟨589,596,12,.geometry,4380104863,4832972⟩,
  ⟨596,604,12,.geometry,4590333702,4752766⟩,
  ⟨604,611,12,.geometry,4562580941,4435852⟩,
  ⟨611,647,12,.geometry,4429326072,4033077⟩,
  ⟨647,654,11,.geometry,4540982667,3895989⟩,
  ⟨654,662,11,.geometry,4492644629,3638768⟩,
  ⟨662,674,11,.geometry,4797761770,3663013⟩,
  ⟨674,716,11,.geometry,4645008337,3341412⟩,
  ⟨716,727,11,.geometry,4422289347,3002341⟩,
  ⟨727,728,11,.off,366078260,0⟩,
  ⟨728,769,11,.off,4733688886,0⟩,
  ⟨769,782,11,.off,4701351634,0⟩,
  ⟨782,795,11,.off,4940803495,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 68663675472 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,11,.off,4827115054,0⟩,
  ⟨837,852,11,.off,4888902917,0⟩,
  ⟨852,866,11,.off,4942053821,0⟩,
  ⟨866,910,11,.off,4967932201,0⟩,
  ⟨910,924,11,.off,4999726149,0⟩,
  ⟨924,968,11,.off,5218108873,0⟩,
  ⟨968,981,11,.off,5175538355,0⟩,
  ⟨981,994,11,.off,5015539821,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 138166 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 138166 40034917191 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149899026120 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68482060349) (y := 81416965771) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 236774884745 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86875858625) (y := 149899026120) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 124856074617 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 63523959632) (y := 61332114985) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 187723114337 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62867039720) (y := 124856074617) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 424497999082 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 236774884745) (y := 187723114337) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 124282415609 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 61868839101) (y := 62413576508) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 186378106689 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 62095691080) (y := 124282415609) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_138166 (atoms : Atoms) : Ideal.Paid params 45110 138166 108698592663 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 138166)
    (x := 68663675472) (y := 40034917191) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_138166 (atoms : Atoms) : Ideal.Paid params 20670 138166 174527208026 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 138166)
    (x := 65828615363) (y := 108698592663) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_138166 atoms)

private theorem M1996_138166 (atoms : Atoms) : Ideal.Paid params 1996 138166 360905314715 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 138166)
    (x := 186378106689) (y := 174527208026) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_138166 atoms)

private theorem M29_138166 (atoms : Atoms) : Ideal.Paid params 29 138166 785403313797 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 138166)
    (x := 424497999082) (y := 360905314715) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_138166 atoms)

private theorem budget : ticks 214428666397 ≤ params.sharpMainLo - ticks 785403313797 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 214428666397 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 785403313797) (amount := 214428666397)
    valid logRange (M29_138166 atoms) budget

end Ideal.G181
