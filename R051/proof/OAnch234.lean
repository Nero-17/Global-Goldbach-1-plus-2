import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G234 and Blocks.VerifiedGroups.V234. -/
namespace Ideal.G234

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1000000000000000,1011000000000000,29,183021⟩
def heads : Array DesignQuote := #[
  ⟨1,4,14310331764362282716,4774942517227383517,6501587751320130507356195⟩,
  ⟨1,5,27724337189557856477,7563458816658073366,6039465092525317309529407⟩,
  ⟨1,6,47506559317819200910,11313856581173282074,5752630338790605669498987⟩,
  ⟨2,5,35683752620859118446,8553538761175037403,5927918243850707227295355⟩,
  ⟨2,6,65026459059847382524,13438925322846164534,5578338387736527416008280⟩,
  ⟨2,7,104871694423797298976,19717786743137290891,5297479358037955601811827⟩,
  ⟨2,8,156974206969246696980,27506548562129345429,5089415512052359847774609⟩,
  ⟨3,8,236833715394586261607,35868916823852435469,5021796271128262475143279⟩,
  ⟨4,8,350465785259684629710,46265800629407685450,5005687469591446151714593⟩,
  ⟨5,8,475484606133783492197,56338212032739429044,5000934052744516744801210⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,9,.progression 6,17926320437,660666473⟩,
  ⟨10,11,10,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16736029507,581522971⟩,
  ⟨12,13,10,.geometry,0,0⟩,
  ⟨13,14,10,.geometry,0,0⟩,
  ⟨14,15,10,.geometry,0,0⟩,
  ⟨15,16,10,.geometry,0,0⟩,
  ⟨16,17,10,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13955976134,417374551⟩,
  ⟨18,19,10,.geometry,0,0⟩,
  ⟨19,20,10,.geometry,0,0⟩,
  ⟨20,22,8,.progression 6,12566018250,346203446⟩,
  ⟨22,24,8,.progression 6,11970338510,317950090⟩,
  ⟨24,25,10,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10934402692,270533118⟩,
  ⟨27,28,10,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86683336179 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,10,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9679385090,218210640⟩,
  ⟨31,32,10,.geometry,0,0⟩,
  ⟨32,33,10,.geometry,0,0⟩,
  ⟨33,35,8,.progression 4,8684082678,180382083⟩,
  ⟨35,66,8,.progression 4,8398884616,169999840⟩,
  ⟨66,67,10,.geometry,0,0⟩,
  ⟨67,70,8,.progression 4,7640326064,143954910⟩,
  ⟨70,72,8,.progression 2,7205469032,130074546⟩,
  ⟨72,75,8,.progression 3,7008309895,123706057⟩,
  ⟨75,76,10,.geometry,0,0⟩,
  ⟨76,79,8,.progression 3,6473609321,107243971⟩,
  ⟨79,80,8,.progression 1,6161580339,98233543⟩,
  ⟨80,81,10,.geometry,0,0⟩,
  ⟨81,82,8,.progression 1,5743866905,86637824⟩,
  ⟨82,83,10,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68253957354 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,8,.progression 1,5270256076,74514489⟩,
  ⟨84,85,7,.progression 1,10027246146,136818311⟩,
  ⟨85,86,7,.progression 1,9470462844,124278923⟩,
  ⟨86,87,7,.progression 0,4525668151,57346154⟩,
  ⟨87,88,10,.geometry,0,0⟩,
  ⟨88,89,10,.geometry,0,0⟩,
  ⟨89,90,7,.progression 0,7931372783,90943638⟩,
  ⟨90,91,7,.progression 0,3734516386,41030413⟩,
  ⟨91,92,7,.progression 0,3680242190,40021231⟩,
  ⟨92,93,7,.progression 0,6825299441,70620797⟩,
  ⟨93,94,7,.progression 13,3261483463,32727662⟩,
  ⟨94,95,7,.progression 13,3142674051,30633435⟩,
  ⟨95,96,7,.progression 13,6029462813,56934463⟩,
  ⟨96,97,7,.progression 13,5696440604,51555264⟩,
  ⟨97,98,10,.geometry,0,0⟩,
  ⟨98,99,7,.progression 13,10528628929,90136098⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81021314755 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,10,.geometry,0,0⟩,
  ⟨128,129,7,.progression 13,2434543644,19791369⟩,
  ⟨129,130,7,.progression 13,6818059280,53157781⟩,
  ⟨130,131,7,.progression 13,6497895242,49293778⟩,
  ⟨131,132,7,.progression 13,2052738250,15136122⟩,
  ⟨132,133,7,.progression 13,3966683529,28762666⟩,
  ⟨133,134,7,.progression 13,5686236935,40389629⟩,
  ⟨134,135,7,.progression 13,3663130645,25645766⟩,
  ⟨135,136,7,.progression 12,1764017555,12169046⟩,
  ⟨136,137,7,.progression 12,6638961803,44039471⟩,
  ⟨137,138,7,.progression 12,1566899187,10037648⟩,
  ⟨138,139,7,.progression 12,4523799854,28353901⟩,
  ⟨139,140,7,.progression 12,4336611444,26571371⟩,
  ⟨140,141,7,.progression 12,4129376281,24693290⟩,
  ⟨141,142,7,.progression 12,3954419493,23185014⟩,
  ⟨142,143,7,.progression 12,3764997574,21633005⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62221230573 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,7,.progression 12,4796617390,27106866⟩,
  ⟨144,145,7,.progression 12,5708510871,31764501⟩,
  ⟨145,146,7,.progression 12,3247216891,17819043⟩,
  ⟨146,147,7,.progression 12,3136521479,17087167⟩,
  ⟨147,148,6,.progression 12,2995594852,16203655⟩,
  ⟨148,149,6,.progression 12,2853355357,15364678⟩,
  ⟨149,150,6,.progression 11,4567649743,24487841⟩,
  ⟨150,151,6,.progression 11,5222149682,27481178⟩,
  ⟨151,152,6,.progression 11,4133141110,21380950⟩,
  ⟨152,153,6,.progression 11,3970201160,20304927⟩,
  ⟨153,154,6,.progression 11,3028145942,15314640⟩,
  ⟨154,155,6,.progression 11,4328252024,21700619⟩,
  ⟨155,156,6,.progression 11,2775904697,13847605⟩,
  ⟨156,157,6,.progression 11,4608645361,22900265⟩,
  ⟨157,158,6,.progression 11,3155397272,15667465⟩,
  ⟨158,159,6,.progression 11,3638961493,18091311⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62492788035 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 11,3468879661,17317026⟩,
  ⟨160,161,6,.progression 11,3865017128,19422300⟩,
  ⟨161,162,6,.progression 11,4744360127,24061905⟩,
  ⟨162,163,6,.progression 11,4023680428,20652755⟩,
  ⟨163,192,6,.progression 11,2894292972,15047518⟩,
  ⟨192,193,6,.progression 11,3684103074,19474556⟩,
  ⟨193,194,6,.progression 11,3529850006,18987594⟩,
  ⟨194,195,6,.progression 11,3829992141,20940217⟩,
  ⟨195,196,6,.progression 11,2426396672,13607185⟩,
  ⟨196,197,6,.progression 11,5402791850,31084022⟩,
  ⟨197,198,6,.progression 11,3322084368,19622188⟩,
  ⟨198,199,6,.progression 11,4601735433,27908499⟩,
  ⟨199,200,6,.progression 11,3376627740,21136460⟩,
  ⟨200,201,6,.progression 11,3246085633,20893239⟩,
  ⟨201,202,6,.progression 11,3418087970,22722246⟩,
  ⟨202,256,5,.progression 11,3275763582,22509073⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 59445135568 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 11,4276010860,30439211⟩,
  ⟨257,258,5,.progression 11,3012344935,22174480⟩,
  ⟨258,260,5,.progression 11,3917538432,30037925⟩,
  ⟨260,261,5,.progression 11,4249941460,33871285⟩,
  ⟨261,262,5,.progression 11,3114457996,25797863⟩,
  ⟨262,264,5,.progression 11,3209299291,27691549⟩,
  ⟨264,265,5,.progression 11,5061081819,45389308⟩,
  ⟨265,266,5,.progression 11,3157092363,29550590⟩,
  ⟨266,267,5,.progression 11,3632715754,35426679⟩,
  ⟨267,269,4,.progression 11,2897929046,29511699⟩,
  ⟨269,270,4,.progression 11,3895540918,41323673⟩,
  ⟨270,271,4,.progression 11,3896409544,43322967⟩,
  ⟨271,273,4,.progression 11,3741387100,43369131⟩,
  ⟨273,274,4,.progression 11,3900972763,47388482⟩,
  ⟨274,275,4,.progression 11,3580922562,45501798⟩,
  ⟨275,277,4,.progression 11,3585348871,47583960⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 59707374314 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3576036567,49594149⟩,
  ⟨278,279,4,.progression 10,3567326903,51584347⟩,
  ⟨279,281,2,.progression 10,3939332582,59560146⟩,
  ⟨281,282,3,.progression 10,3273768005,51672659⟩,
  ⟨282,283,3,.progression 10,3851260156,63694913⟩,
  ⟨283,284,3,.geometry,3575202494,57149859⟩,
  ⟨284,286,3,.geometry,3651099697,55448728⟩,
  ⟨286,287,3,.geometry,4018800399,57695308⟩,
  ⟨287,288,3,.geometry,3439089466,46676989⟩,
  ⟨288,290,1,.geometry,3878117686,49932969⟩,
  ⟨290,291,1,.geometry,3066426563,37454551⟩,
  ⟨291,320,1,.geometry,4094009737,47372992⟩,
  ⟨320,322,1,.geometry,3406467077,37273673⟩,
  ⟨322,323,1,.geometry,3433227478,35643292⟩,
  ⟨323,325,1,.geometry,4073381614,40014552⟩,
  ⟨325,326,1,.geometry,3970291800,36777071⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 59591384422 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3737231399,32758662⟩,
  ⟨327,328,1,.geometry,3518740114,29189698⟩,
  ⟨328,330,1,.geometry,3578326908,28088509⟩,
  ⟨330,331,1,.geometry,3623945340,26857366⟩,
  ⟨331,332,0,.geometry,3536663105,24752044⟩,
  ⟨332,334,0,.geometry,4031068574,26753555⟩,
  ⟨334,335,0,.geometry,3749496038,23579784⟩,
  ⟨335,336,0,.geometry,3644900638,21704096⟩,
  ⟨336,340,0,.geometry,3541925504,19953890⟩,
  ⟨340,341,0,.geometry,4037471357,21549652⟩,
  ⟨341,345,0,.geometry,3870821699,19548383⟩,
  ⟨345,349,0,.geometry,3483281742,16623151⟩,
  ⟨349,352,0,.geometry,3778696286,17070755⟩,
  ⟨352,384,0,.geometry,3837406355,16403849⟩,
  ⟨384,389,0,.geometry,3516845445,14168100⟩,
  ⟨389,394,0,.geometry,3882828165,14811693⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 59723461856 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3946405673,14188038⟩,
  ⟨398,402,0,.geometry,3970161290,13474071⟩,
  ⟨402,407,0,.geometry,3916886468,12531335⟩,
  ⟨407,411,13,.geometry,3631263566,11006651⟩,
  ⟨411,418,13,.geometry,3882867304,11136239⟩,
  ⟨418,452,13,.geometry,3694322387,10045921⟩,
  ⟨452,458,13,.geometry,4085015805,10506130⟩,
  ⟨458,463,13,.geometry,3694507787,8987776⟩,
  ⟨463,470,13,.geometry,3782013158,8707023⟩,
  ⟨470,475,13,.geometry,4259317407,9264581⟩,
  ⟨475,482,13,.geometry,3843578385,7902492⟩,
  ⟨482,516,13,.geometry,3920967470,7612870⟩,
  ⟨516,522,13,.geometry,3834501465,7038677⟩,
  ⟨522,528,13,.geometry,3878514843,6726209⟩,
  ⟨528,533,13,.geometry,4283215223,7004851⟩,
  ⟨533,540,13,.geometry,3779228278,5831427⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 62554730800 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,13,.geometry,3884709161,5656862⟩,
  ⟨546,581,13,.geometry,4087092678,5610488⟩,
  ⟨581,589,13,.geometry,4111213511,5318464⟩,
  ⟨589,596,13,.geometry,4043647088,4926171⟩,
  ⟨596,604,13,.geometry,4224108099,4844416⟩,
  ⟨604,611,13,.geometry,4184995172,4521388⟩,
  ⟨611,647,13,.geometry,4048874812,4110844⟩,
  ⟨647,654,13,.geometry,4158243222,3971110⟩,
  ⟨654,662,13,.geometry,4129778682,3708926⟩,
  ⟨662,674,13,.geometry,4427987892,3733635⟩,
  ⟨674,716,13,.geometry,4304734441,3405830⟩,
  ⟨716,728,13,.geometry,4456727924,3306621⟩,
  ⟨728,769,13,.geometry,4424483439,3079297⟩,
  ⟨769,782,12,.geometry,4400437833,2876912⟩,
  ⟨782,795,12,.geometry,4611552520,2844510⟩,
  ⟨795,837,12,.geometry,4492461087,2614300⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 68055577335 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,843,12,.geometry,1802555026,1005489⟩,
  ⟨843,852,12,.off,2732759871,0⟩,
  ⟨852,866,12,.off,4571486472,0⟩,
  ⟨866,910,12,.off,4580891046,0⟩,
  ⟨910,924,12,.off,4595258409,0⟩,
  ⟨924,968,12,.off,4780095333,0⟩,
  ⟨968,981,12,.off,4724857704,0⟩,
  ⟨981,1024,12,.off,4832564284,0⟩,
  ⟨1024,1037,12,.off,4717171518,0⟩,
  ⟨1037,1051,12,.off,5002395847,0⟩,
  ⟨1051,1097,12,.off,4843366525,0⟩,
  ⟨1097,1155,12,.off,4863788731,0⟩,
  ⟨1155,1182,12,.off,5087371717,0⟩,
  ⟨1182,1229,12,.off,3600809185,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 183021 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 183021 60736377157 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149275272109 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68253957354) (y := 81021314755) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235958608288 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86683336179) (y := 149275272109) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 121937923603 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62492788035) (y := 59445135568) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 184159154176 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62221230573) (y := 121937923603) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 420117762464 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235958608288) (y := 184159154176) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 119314846278 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 59591384422) (y := 59723461856) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 179022220592 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 59707374314) (y := 119314846278) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_183021 (atoms : Atoms) : Ideal.Paid params 45110 183021 128791954492 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 98458) (c := 183021)
    (x := 68055577335) (y := 60736377157) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_183021 (atoms : Atoms) : Ideal.Paid params 20670 183021 191346685292 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 183021)
    (x := 62554730800) (y := 128791954492) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_183021 atoms)

private theorem M1996_183021 (atoms : Atoms) : Ideal.Paid params 1996 183021 370368905884 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 183021)
    (x := 179022220592) (y := 191346685292) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_183021 atoms)

private theorem M29_183021 (atoms : Atoms) : Ideal.Paid params 29 183021 790486668348 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 183021)
    (x := 420117762464) (y := 370368905884) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_183021 atoms)

private theorem budget : ticks 209392149194 ≤ params.sharpMainLo - ticks 790486668348 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 209392149194 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 790486668348) (amount := 209392149194)
    valid logRange (M29_183021 atoms) budget

end Ideal.G234
