import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G407 and Blocks.VerifiedGroups.V407. -/
namespace Ideal.G407

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨5219308497622198,5250624348607931,29,378477⟩
def heads : Array DesignQuote := #[
  ⟨1,4,6263869680420399296,2090073989360666621,6501587498443055945126963⟩,
  ⟨1,5,12135403114870390435,3310655256113286892,6039464857622348537262547⟩,
  ⟨2,5,15619373604633691786,3744030177791745325,5927918013286315714674584⟩,
  ⟨2,6,28463165981830017912,5882447413953569097,5578338170768927136742666⟩,
  ⟨2,7,45904089261619837382,8630812423585311818,5297479151994273065583688⟩,
  ⟨2,8,68710225424122747414,12040086656409663330,5089415314101250803970752⟩,
  ⟨3,8,103666076800957432666,15700438237653693267,5021796075807181123503130⟩,
  ⟨4,8,153404750701509310181,20251332061819361729,5005687274896911231983561⟩,
  ⟨5,8,208127601043339568020,24660198767186014877,5000933858234864378748279⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17889298079,639199190⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16698778293,560947985⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13920952946,397533647⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12532076944,326032523⟩,
  ⟨22,24,8,.progression 5,11936853165,297626842⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10901696804,251445139⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86352441557 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9647596233,201006801⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8652994794,165331849⟩,
  ⟨35,66,8,.progression 5,8367989723,155858044⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7609844639,131673801⟩,
  ⟨70,72,7,.progression 4,7174831672,118485221⟩,
  ⟨72,75,7,.progression 4,6977595015,112792440⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6442679966,98097044⟩,
  ⟨79,80,7,.progression 3,6130516928,90049352⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5712611790,79323159⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67869278471 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5238768978,68106130⟩,
  ⟨84,85,7,.progression 3,9964344727,124911337⟩,
  ⟨85,86,7,.progression 2,9409165710,112804962⟩,
  ⟨86,87,7,.progression 2,4495619359,51969540⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7874443703,82069590⟩,
  ⟨90,91,7,.progression 1,3706698115,36895384⟩,
  ⟨91,92,7,.progression 1,3652573385,35954516⟩,
  ⟨92,93,7,.progression 1,6771439083,63122530⟩,
  ⟨93,94,7,.progression 1,3234965644,29225399⟩,
  ⟨94,95,7,.progression 0,3116477530,27393559⟩,
  ⟨95,96,7,.progression 0,5977756517,50851110⟩,
  ⟨96,97,7,.progression 0,5645621847,45963184⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10429254551,80132648⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80326529038 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2410208326,17539023⟩,
  ⟨129,130,6,.progression 0,6745445781,46961194⟩,
  ⟨130,131,6,.progression 12,6424980745,43107873⟩,
  ⟨131,132,6,.progression 12,2028321371,13056674⟩,
  ⟨132,133,6,.progression 12,3917704685,24581230⟩,
  ⟨133,134,6,.progression 12,5612483337,34073001⟩,
  ⟨134,135,6,.progression 12,3613817492,21412274⟩,
  ⟨135,136,6,.progression 12,1739282079,10042223⟩,
  ⟨136,137,6,.progression 12,6539508639,36296105⟩,
  ⟨137,138,6,.progression 12,1541915222,8261754⟩,
  ⟨138,139,6,.progression 12,4448605170,23315199⟩,
  ⟨139,140,6,.progression 12,4261149186,21825131⟩,
  ⟨140,141,6,.progression 12,4053604206,20254700⟩,
  ⟨141,142,6,.progression 12,3878372654,18993050⟩,
  ⟨142,143,6,.progression 12,3688639237,17694314⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61261451875 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4694420139,22062248⟩,
  ⟨144,145,6,.progression 11,5580243283,25409828⟩,
  ⟨145,146,6,.progression 11,3169916646,13974336⟩,
  ⟨146,147,6,.progression 11,3058998203,13221566⟩,
  ⟨147,148,6,.progression 11,2918948680,12310628⟩,
  ⟨148,149,6,.progression 11,2778424304,11442727⟩,
  ⟨149,150,6,.progression 11,4445019811,17977782⟩,
  ⟨150,151,6,.progression 11,5078086721,20138770⟩,
  ⟨151,152,6,.progression 11,4015683740,15636595⟩,
  ⟨152,153,6,.progression 11,3854665978,14825129⟩,
  ⟨153,154,6,.progression 11,2937453721,11158894⟩,
  ⟨154,155,6,.progression 11,4194705952,15778401⟩,
  ⟨155,156,6,.progression 11,2688142022,10050878⟩,
  ⟨156,157,6,.progression 11,4457923244,16581021⟩,
  ⟨157,158,6,.progression 10,3049293531,11291128⟩,
  ⟨158,159,6,.progression 10,3513305078,12807469⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60679898453 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3345130672,11994232⟩,
  ⟨160,161,6,.progression 10,3722664856,13168522⟩,
  ⟨161,162,6,.progression 10,4563809637,15964408⟩,
  ⟨162,163,6,.progression 10,3865296423,13403453⟩,
  ⟨163,192,5,.progression 10,2776076755,9576054⟩,
  ⟨192,193,5,.progression 10,3525854631,12127987⟩,
  ⟨193,194,5,.progression 10,3371021126,11593543⟩,
  ⟨194,195,5,.progression 10,3650755546,12576599⟩,
  ⟨195,196,5,.progression 10,2306382257,7988598⟩,
  ⟨196,197,5,.progression 10,5121631899,17881798⟩,
  ⟨197,198,5,.progression 10,3140646728,11078409⟩,
  ⟨198,199,5,.progression 10,4338712390,15490023⟩,
  ⟨199,200,5,.progression 10,3173477834,11516284⟩,
  ⟨200,201,5,.progression 10,3042242136,11216293⟩,
  ⟨201,202,5,.progression 10,3193010369,12008033⟩,
  ⟨202,256,5,.progression 10,3054372417,11728847⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56390398759 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3981112487,15647055⟩,
  ⟨257,258,5,.progression 10,2800593555,11264698⟩,
  ⟨258,260,5,.progression 10,3635708205,15060239⟩,
  ⟨260,261,5,.progression 10,3937416769,16790701⟩,
  ⟨261,262,5,.progression 10,2880358067,12656926⟩,
  ⟨262,264,5,.progression 10,2962391176,13450764⟩,
  ⟨264,265,5,.progression 10,4663003849,21857252⟩,
  ⟨265,266,5,.progression 10,2902585937,14106155⟩,
  ⟨266,267,5,.progression 10,3332821303,16782182⟩,
  ⟨267,269,5,.progression 10,2655338153,13879781⟩,
  ⟨269,270,5,.progression 10,3570052881,19318757⟩,
  ⟨270,271,5,.progression 10,3571579434,20125975⟩,
  ⟨271,273,5,.progression 10,3430122021,20044955⟩,
  ⟨273,274,5,.progression 10,3577207523,21788421⟩,
  ⟨274,275,5,.progression 10,3284427867,20825710⟩,
  ⟨275,277,4,.progression 10,3283997364,21691167⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 54744007329 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3269602409,22566403⟩,
  ⟨278,279,4,.progression 10,3255756586,23454632⟩,
  ⟨279,281,4,.progression 10,3588528292,27061355⟩,
  ⟨281,282,4,.progression 10,2983970855,23463122⟩,
  ⟨282,283,4,.progression 10,3513674370,28904115⟩,
  ⟨283,284,4,.progression 10,3264870827,28036351⟩,
  ⟨284,286,4,.progression 10,3337356811,29892336⟩,
  ⟨286,287,4,.progression 10,3677438697,34492976⟩,
  ⟨287,288,4,.progression 9,3150492690,30914540⟩,
  ⟨288,290,3,.progression 9,3554420320,36365679⟩,
  ⟨290,291,3,.progression 9,2809359154,30012480⟩,
  ⟨291,320,3,.progression 9,3749200537,41869793⟩,
  ⟨320,322,3,.progression 9,3118135304,36454782⟩,
  ⟨322,323,3,.geometry,3141223545,37342839⟩,
  ⟨323,325,3,.geometry,3725107622,41922529⟩,
  ⟨325,326,3,.geometry,3628869684,38530678⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 54279292313 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3414048702,34320663⟩,
  ⟨327,328,3,.geometry,3212697160,30581523⟩,
  ⟨328,330,3,.geometry,3265250485,29427826⟩,
  ⟨330,331,2,.geometry,3295308993,28137979⟩,
  ⟨331,332,2,.geometry,3206369224,25932270⟩,
  ⟨332,334,2,.geometry,3653490413,28029216⟩,
  ⟨334,335,2,.geometry,3397199238,24704114⟩,
  ⟨335,336,2,.geometry,3301309934,22738988⟩,
  ⟨336,340,2,.geometry,3206889941,20905329⟩,
  ⟨340,341,1,.geometry,3652274958,22577178⟩,
  ⟨341,345,1,.geometry,3497020724,20480485⟩,
  ⟨345,349,1,.geometry,3142613153,17415772⟩,
  ⟨349,352,1,.geometry,3404473764,17884718⟩,
  ⟨352,384,1,.geometry,3452444055,17186012⟩,
  ⟨384,389,1,.geometry,3159041159,14843658⟩,
  ⟨389,394,1,.geometry,3482550037,15517938⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54113665609 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3533618374,14864544⟩,
  ⟨398,402,1,.geometry,3548890836,14116534⟩,
  ⟨402,407,1,.geometry,3495037044,13128845⟩,
  ⟨407,411,1,.geometry,3243019763,11531462⟩,
  ⟨411,418,0,.geometry,3473255719,11667227⟩,
  ⟨418,452,0,.geometry,3302416553,10524921⟩,
  ⟨452,458,0,.geometry,3649041689,11007071⟩,
  ⟨458,463,0,.geometry,3297756319,9416319⟩,
  ⟨463,470,0,.geometry,3373283818,9122178⟩,
  ⟨470,475,0,.geometry,3795906333,9706319⟩,
  ⟨475,482,0,.geometry,3422530697,8279285⟩,
  ⟨482,516,0,.geometry,3488365936,7975851⟩,
  ⟨516,522,0,.geometry,3408396466,7374280⟩,
  ⟨522,528,0,.geometry,3444305326,7046912⟩,
  ⟨528,533,0,.geometry,3799922431,7338837⟩,
  ⟨533,540,0,.geometry,3349400970,6109463⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 55784358322 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3439304299,5926573⟩,
  ⟨546,581,0,.geometry,3614539821,5877986⟩,
  ⟨581,589,0,.geometry,3631778306,5572037⟩,
  ⟨589,596,12,.geometry,3556130639,5161038⟩,
  ⟨596,604,12,.geometry,3693459028,5075382⟩,
  ⟨604,611,12,.geometry,3637885589,4736951⟩,
  ⟨611,647,12,.geometry,3497613223,4306832⟩,
  ⟨647,654,12,.geometry,3569454152,4160433⟩,
  ⟨654,662,12,.geometry,3522072611,3885746⟩,
  ⟨662,674,12,.geometry,3750721749,3911630⟩,
  ⟨674,716,12,.geometry,3620741871,3568195⟩,
  ⟨716,728,12,.geometry,3721480065,3464253⟩,
  ⟨728,769,12,.geometry,3667432543,3226089⟩,
  ⟨769,782,12,.geometry,3630610911,3014053⟩,
  ⟨782,795,12,.geometry,3802922671,2980102⟩,
  ⟨795,837,12,.geometry,3702834978,2738914⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 58126588670 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3737034839,2606870⟩,
  ⟨852,866,12,.geometry,3763886336,2474194⟩,
  ⟨866,910,12,.geometry,3769478406,2334747⟩,
  ⟨910,924,12,.geometry,3779071356,2204653⟩,
  ⟨924,968,12,.geometry,3928692137,2158296⟩,
  ⟨968,981,12,.geometry,3880833534,2005521⟩,
  ⟨981,1024,12,.geometry,3966707725,1927457⟩,
  ⟨1024,1037,12,.geometry,3869421016,1768579⟩,
  ⟨1037,1051,12,.geometry,4100529097,1760007⟩,
  ⟨1051,1097,12,.geometry,3967359470,1599400⟩,
  ⟨1097,1155,12,.geometry,3981193229,1506799⟩,
  ⟨1155,1173,12,.geometry,2683424074,962514⟩,
  ⟨1173,1182,12,.off,1476837465,0⟩,
  ⟨1182,1238,12,.off,4168734785,0⟩,
  ⟨1238,1291,11,.off,4230728995,0⟩,
  ⟨1291,1345,11,.off,4178848036,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 59506089537 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4330382877,0⟩,
  ⟨1372,1377,11,.off,4258779279,0⟩,
  ⟨1377,1410,11,.off,4258278116,0⟩,
  ⟨1410,1415,11,.off,4390663766,0⟩,
  ⟨1415,1420,11,.off,4311295960,0⟩,
  ⟨1420,1425,11,.off,4460454185,0⟩,
  ⟨1425,1429,11,.off,4392847157,0⟩,
  ⟨1429,1433,11,.off,4420143031,0⟩,
  ⟨1433,1439,11,.off,4605922472,0⟩,
  ⟨1439,1443,11,.off,4662915496,0⟩,
  ⟨1443,1476,11,.off,4648130831,0⟩,
  ⟨1476,1480,11,.off,4680952395,0⟩,
  ⟨1480,1483,11,.off,2768455574,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 378477 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 378477 56189221139 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148195807509 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67869278471) (y := 80326529038) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234548249066 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86352441557) (y := 148195807509) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117070297212 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60679898453) (y := 56390398759) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178331749087 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61261451875) (y := 117070297212) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 412879998153 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234548249066) (y := 178331749087) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 108392957922 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 54279292313) (y := 54113665609) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 163136965251 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 54744007329) (y := 108392957922) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 113910946992 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 55784358322) (y := 58126588670) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_378477 (atoms : Atoms) : Ideal.Paid params 98458 378477 115695310676 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 378477)
    (x := 59506089537) (y := 56189221139) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_378477 (atoms : Atoms) : Ideal.Paid params 20670 378477 229606257668 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 378477)
    (x := 113910946992) (y := 115695310676) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_378477 atoms)

private theorem M1996_378477 (atoms : Atoms) : Ideal.Paid params 1996 378477 392743222919 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 378477)
    (x := 163136965251) (y := 229606257668) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_378477 atoms)

private theorem M29_378477 (atoms : Atoms) : Ideal.Paid params 29 378477 805623221072 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 378477)
    (x := 412879998153) (y := 392743222919) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_378477 atoms)

private theorem budget : ticks 194323586072 ≤ params.sharpMainLo - ticks 805623221072 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 194323586072 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 805623221072) (amount := 194323586072)
    valid logRange (M29_378477 atoms) budget

end Ideal.G407
