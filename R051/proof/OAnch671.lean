import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G671 and Blocks.VerifiedGroups.V671. -/
namespace Ideal.G671

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3330004104861531750,3369964154119870131,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,299652349736887727,99985503762468505,7856166568077790186666323⟩,
  ⟨1,5,580536059105530135,158375988243175177,7297762571817359021437590⟩,
  ⟨2,5,747203079188155614,179107890598122715,7162975400306220464313412⟩,
  ⟨2,6,1361627300997553047,281406051189742804,6740562032445420164754607⟩,
  ⟨2,7,2195970051904863161,412883052200232884,6401187189890589154852661⟩,
  ⟨2,8,3286974986034676437,575976800731890081,6149774105367377787749286⟩,
  ⟨2,9,4671750638467677480,772472113177038345,5969114908301370067225357⟩,
  ⟨2,10,6326179907301686558,1000679303707957123,5812878071416636130254563⟩,
  ⟨2,11,8299269570010715568,1262832314611389189,5692308362453962984478248⟩,
  ⟨2,12,10583474788141891790,1558314132084269103,5591016365718511004554073⟩,
  ⟨2,13,13167829053341599844,1886590350903829826,5500737004254136229528249⟩,
  ⟨2,14,16078014316625911437,2248567752326479075,5423689941051970827193745⟩,
  ⟨3,13,22031368847050444487,2750081366247364018,5316884007257409748672074⟩,
  ⟨3,14,27150273154842701531,3315724158140739142,5221283593729718936837483⟩,
  ⟨3,15,32906774816615606822,3938640642376401616,5140336442631287023663326⟩,
  ⟨4,15,59024340787157779308,6142938291840326915,5068122547580370962223539⟩,
  ⟨5,15,104864329075117420475,9589597119776602481,5032922795913865765813830⟩,
  ⟨6,15,185069872936202697215,14967567564897847009,5016754314378335765972965⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8674081248,156689370⟩,
  ⟨35,66,17,.progression 14,8388139505,147063920⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7627594742,122901619⟩,
  ⟨70,72,17,.progression 14,7191588064,110051898⟩,
  ⟨72,75,17,.progression 14,6993899458,104502487⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6457757834,90171393⟩,
  ⟨79,80,17,.progression 14,6144877176,82344866⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5726008824,72341361⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 12,5251070875,61803746⟩,
  ⟨84,85,17,.progression 11,9987758494,112739068⟩,
  ⟨85,86,17,.progression 11,9431289557,101373001⟩,
  ⟨86,87,17,.progression 10,4506194379,46597394⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87588840279 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7892978845,72928133⟩,
  ⟨90,91,17,.progression 9,3715423273,32613679⟩,
  ⟨91,92,17,.progression 9,3661170411,31738097⟩,
  ⟨92,93,17,.progression 8,6787370834,55155845⟩,
  ⟨93,94,16,.progression 8,3242217365,25359161⟩,
  ⟨94,95,16,.progression 7,3123043002,23682783⟩,
  ⟨95,96,16,.progression 7,5989405776,43831688⟩,
  ⟨96,97,16,.progression 7,5655338407,39441475⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 7,10443643825,68282277⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2412645917,14770374⟩,
  ⟨129,130,16,.progression 6,6750729260,39069959⟩,
  ⟨130,131,16,.progression 5,6429462453,35712554⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66586015393 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2029530007,10773157⟩,
  ⟨132,133,16,.progression 5,3919769902,20225503⟩,
  ⟨133,134,16,.progression 5,5614909110,27924415⟩,
  ⟨134,135,16,.progression 5,3615107518,17491947⟩,
  ⟨135,136,16,.progression 4,1739753210,8172754⟩,
  ⟨136,137,16,.progression 4,6540312055,29199171⟩,
  ⟨137,138,16,.progression 4,1541873329,6566508⟩,
  ⟨138,139,16,.progression 4,4448013021,18370802⟩,
  ⟨139,140,16,.progression 4,4260060158,17022524⟩,
  ⟨140,141,16,.progression 3,4051960915,15595933⟩,
  ⟨141,142,16,.progression 3,3876257379,14386207⟩,
  ⟨142,143,16,.progression 3,3686008652,13138409⟩,
  ⟨143,144,16,.progression 3,4690299235,16117392⟩,
  ⟨144,145,16,.progression 3,5574295752,18433146⟩,
  ⟨145,146,16,.progression 2,3165849716,10029283⟩,
  ⟨146,147,16,.progression 2,3054617550,9393060⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62061457720 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 2,2913981285,8622172⟩,
  ⟨148,149,15,.progression 2,2772012392,7886419⟩,
  ⟨149,150,15,.progression 1,4432415163,12201736⟩,
  ⟨150,151,15,.progression 1,5060304479,13396949⟩,
  ⟨151,152,15,.progression 1,3998609220,10167113⟩,
  ⟨152,153,15,.progression 1,3835900249,9459092⟩,
  ⟨153,154,15,.progression 1,2920896103,6953726⟩,
  ⟨154,155,15,.progression 0,4167621354,9567434⟩,
  ⟨155,156,15,.progression 0,2668926769,5932105⟩,
  ⟨156,157,15,.progression 0,4421644066,9415880⟩,
  ⟨157,158,15,.progression 0,3021915750,6222976⟩,
  ⟨158,159,15,.progression 0,3478858779,6947479⟩,
  ⟨159,160,15,.progression 0,3308834153,6376010⟩,
  ⟨160,161,15,.progression 0,3678322112,6857487⟩,
  ⟨161,162,15,.progression 0,4504308568,8133575⟩,
  ⟨162,163,15,.progression 21,3810245530,6619467⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59129555592 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2734154001,4587648⟩,
  ⟨192,193,15,.progression 21,3470455252,5608086⟩,
  ⟨193,194,15,.progression 21,3316050105,5180970⟩,
  ⟨194,195,15,.progression 21,3589296274,5454137⟩,
  ⟨195,196,15,.progression 21,2265744803,3315978⟩,
  ⟨196,197,15,.progression 21,5027472851,7119013⟩,
  ⟨197,198,15,.progression 21,3080489550,4233535⟩,
  ⟨198,199,15,.progression 21,4252288347,5690013⟩,
  ⟨199,200,15,.progression 21,3107372222,4042112⟩,
  ⟨200,201,14,.progression 21,2974748205,3787464⟩,
  ⟨201,202,14,.progression 21,3116779943,3882648⟩,
  ⟨202,256,14,.progression 21,2976326240,3639139⟩,
  ⟨256,257,14,.progression 20,3872249182,4613630⟩,
  ⟨257,258,14,.progression 20,2719167078,3152780⟩,
  ⟨258,260,14,.progression 20,3522184629,3961297⟩,
  ⟨260,261,14,.progression 20,3806237990,4169140⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53903454262 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2778223290,2970776⟩,
  ⟨262,264,14,.progression 20,2850426145,2978557⟩,
  ⟨264,265,14,.progression 20,4476136586,4586788⟩,
  ⟨265,266,14,.progression 20,2778697884,2793435⟩,
  ⟨266,267,14,.progression 20,3181930558,3148306⟩,
  ⟨267,269,14,.progression 20,2527759701,2466487⟩,
  ⟨269,270,14,.progression 20,3389187829,3272626⟩,
  ⟨270,271,14,.progression 20,3379480383,3232618⟩,
  ⟨271,273,14,.progression 20,3235782376,3076570⟩,
  ⟨273,274,14,.progression 20,3362543462,3183821⟩,
  ⟨274,275,14,.progression 19,3076344309,2871950⟩,
  ⟨275,277,14,.progression 19,3069751128,2818535⟩,
  ⟨277,278,14,.progression 19,3050360441,2758264⟩,
  ⟨278,279,14,.progression 19,3031477721,2707274⟩,
  ⟨279,281,14,.progression 19,3334050812,2945946⟩,
  ⟨281,282,14,.progression 19,2766627181,2426633⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50337018392 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3250178230,2835293⟩,
  ⟨283,284,14,.progression 19,3013079933,2621193⟩,
  ⟨284,286,14,.progression 19,3072739727,2671870⟩,
  ⟨286,287,14,.progression 19,3376784384,2942262⟩,
  ⟨287,288,14,.progression 19,2884874336,2525313⟩,
  ⟨288,290,14,.progression 19,3249651323,2863779⟩,
  ⟨290,291,13,.progression 19,2566988346,2282816⟩,
  ⟨291,320,13,.progression 19,3421541379,3079886⟩,
  ⟨320,322,13,.progression 19,2841867372,2596192⟩,
  ⟨322,323,13,.progression 19,2859213026,2653800⟩,
  ⟨323,325,13,.progression 19,3385892681,3201717⟩,
  ⟨325,326,13,.progression 19,3293275827,3182797⟩,
  ⟨326,327,12,.progression 19,3091139147,3057094⟩,
  ⟨327,328,11,.progression 19,2901120925,2941329⟩,
  ⟨328,330,11,.progression 19,2938231729,3060828⟩,
  ⟨330,331,11,.progression 19,2962625574,3179093⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49154899201 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2879993760,3188354⟩,
  ⟨332,334,10,.progression 19,3277821332,3745883⟩,
  ⟨334,335,10,.progression 19,3042741306,3596714⟩,
  ⟨335,336,10,.progression 19,2951597768,3614148⟩,
  ⟨336,340,10,.progression 19,2861796846,3635128⟩,
  ⟨340,341,10,.progression 19,3254800041,4288089⟩,
  ⟨341,345,9,.progression 19,3112591364,4260305⟩,
  ⟨345,349,9,.progression 19,2791531693,3978156⟩,
  ⟨349,352,9,.progression 19,3018031983,4474532⟩,
  ⟨352,384,9,.progression 19,3054095641,4714067⟩,
  ⟨384,389,9,.progression 19,2787975511,4494826⟩,
  ⟨389,394,8,.progression 19,3064734989,5147312⟩,
  ⟨394,398,8,.progression 19,3098937694,5443495⟩,
  ⟨398,402,8,.progression 19,3101498973,5691501⟩,
  ⟨402,407,8,.progression 19,3043163769,5840440⟩,
  ⟨407,411,8,.progression 19,2813389454,5636641⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48226451715 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,8,.progression 19,3004417739,6298765⟩,
  ⟨418,452,7,.progression 19,2852585989,6252224⟩,
  ⟨452,458,7,.progression 19,3146435605,7225720⟩,
  ⟨458,463,7,.progression 19,2838329839,6828090⟩,
  ⟨463,470,7,.progression 19,2897861625,7298749⟩,
  ⟨470,475,7,.progression 18,3254348072,8589630⟩,
  ⟨475,482,7,.progression 18,2928155304,8076986⟩,
  ⟨482,516,7,.progression 18,2977953195,8590528⟩,
  ⟨516,522,7,.progression 18,2903225395,8749639⟩,
  ⟨522,528,6,.progression 18,2924171433,9219415⟩,
  ⟨528,533,6,.geometry,3213779533,10451524⟩,
  ⟨533,540,6,.geometry,2821670626,8700724⟩,
  ⟨540,546,6,.geometry,2885747836,8440262⟩,
  ⟨546,581,6,.geometry,3019941180,8371067⟩,
  ⟨581,589,6,.geometry,3021021630,7935352⟩,
  ⟨589,596,5,.geometry,2950810653,7350033⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47768834362 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3059628101,7228046⟩,
  ⟨604,611,5,.geometry,3008418238,6746072⟩,
  ⟨611,647,5,.geometry,2887064832,6133522⟩,
  ⟨647,654,5,.geometry,2940800122,5925029⟩,
  ⟨654,662,5,.geometry,2896076607,5533837⟩,
  ⟨662,674,5,.geometry,3077670804,5570698⟩,
  ⟨674,716,5,.geometry,2964569331,5081598⟩,
  ⟨716,728,5,.geometry,3040160405,4933569⟩,
  ⟨728,769,5,.geometry,2989050311,4594390⟩,
  ⟨769,782,4,.geometry,2949558248,4292421⟩,
  ⟨782,795,4,.geometry,3075833545,4244068⟩,
  ⟨795,837,4,.geometry,2981151571,3900583⟩,
  ⟨837,852,4,.geometry,2994239486,3712532⟩,
  ⟨852,866,4,.geometry,3000623933,3523583⟩,
  ⟨866,910,4,.geometry,2989525839,3324990⟩,
  ⟨910,924,4,.geometry,2981065885,3139717⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 47913321913 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3081952538,3073697⟩,
  ⟨968,981,4,.geometry,3026803001,2856124⟩,
  ⟨981,1024,4,.geometry,3075286916,2744949⟩,
  ⟨1024,1037,3,.geometry,2981497034,2518685⟩,
  ⟨1037,1051,3,.geometry,3131715448,2506475⟩,
  ⟨1051,1097,3,.geometry,3002699563,2277747⟩,
  ⟨1097,1155,3,.geometry,2985152117,2145871⟩,
  ⟨1155,1182,3,.geometry,3089617423,2102477⟩,
  ⟨1182,1238,3,.geometry,3064573911,1974935⟩,
  ⟨1238,1291,3,.geometry,3090172871,1886117⟩,
  ⟨1291,1345,3,.geometry,3042259117,1757162⟩,
  ⟨1345,1372,3,.geometry,3141849861,1716860⟩,
  ⟨1372,1377,3,.geometry,3078887202,1590444⟩,
  ⟨1377,1410,2,.geometry,3062931545,1499490⟩,
  ⟨1410,1415,2,.geometry,3136865288,1454894⟩,
  ⟨1415,1420,2,.geometry,3059064175,1345335⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49084779272 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3142207645,1309309⟩,
  ⟨1425,1429,2,.geometry,3071749125,1212818⟩,
  ⟨1429,1433,2,.geometry,3067108452,1146825⟩,
  ⟨1433,1439,2,.geometry,3170682341,1122511⟩,
  ⟨1439,1443,1,.geometry,3181753865,1067044⟩,
  ⟨1443,1476,1,.geometry,3141870317,997637⟩,
  ⟨1476,1480,1,.geometry,3133624720,942276⟩,
  ⟨1480,1485,1,.geometry,3100743256,882434⟩,
  ⟨1485,1490,1,.geometry,3127224390,842849⟩,
  ⟨1490,1495,1,.geometry,3190947194,813333⟩,
  ⟨1495,1499,1,.geometry,3195819948,770521⟩,
  ⟨1499,1539,1,.geometry,3139564154,715613⟩,
  ⟨1539,1544,1,.geometry,3211665325,692270⟩,
  ⟨1544,1549,1,.geometry,3223018074,656379⟩,
  ⟨1549,1554,1,.geometry,3231576390,621728⟩,
  ⟨1554,1600,0,.geometry,3207046268,584253⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50550979264 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3258484290,562379⟩,
  ⟨1605,1610,0,.geometry,3229923044,527977⟩,
  ⟨1610,1615,0,.geometry,3232110107,499999⟩,
  ⟨1615,1666,0,.geometry,3264774318,478025⟩,
  ⟨1666,1671,0,.geometry,3283565760,454888⟩,
  ⟨1671,1676,0,.geometry,3260561989,427199⟩,
  ⟨1676,1729,0,.geometry,3312679777,410457⟩,
  ⟨1729,1734,0,.geometry,3303204937,386883⟩,
  ⟨1734,1739,0,.geometry,3326563264,368135⟩,
  ⟨1739,1795,0,.geometry,3329793981,348111⟩,
  ⟨1795,1800,0,.geometry,3339344049,329639⟩,
  ⟨1800,1856,0,.geometry,3362008735,313206⟩,
  ⟨1856,1861,0,.geometry,3357228321,295193⟩,
  ⟨1861,1920,21,.geometry,3424363068,284386⟩,
  ⟨1920,1925,21,.geometry,3443897813,270785⟩,
  ⟨1925,1985,21,.geometry,3385805815,252094⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 53120518624 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3438619415,242334⟩,
  ⟨1991,2051,21,.geometry,3423820590,228285⟩,
  ⟨2051,2058,21,.geometry,3463326720,218429⟩,
  ⟨2058,2119,21,.geometry,2830401876,169626⟩,
  ⟨2119,2122,21,.off,658892778,0⟩,
  ⟨2122,2180,21,.off,3439220097,0⟩,
  ⟨2180,2184,21,.off,3500467481,0⟩,
  ⟨2184,2244,21,.off,3505988246,0⟩,
  ⟨2244,2306,21,.off,3518359617,0⟩,
  ⟨2306,2369,21,.off,3576579438,0⟩,
  ⟨2369,2433,21,.off,3565757210,0⟩,
  ⟨2433,2497,21,.off,3586825840,0⟩,
  ⟨2497,2561,21,.off,3609410534,0⟩,
  ⟨2561,2625,21,.off,3625773099,0⟩,
  ⟨2625,2689,21,.off,3672658832,0⟩,
  ⟨2689,2754,21,.off,3704793238,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 53121753685 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3735992569,0⟩,
  ⟨2819,2884,21,.off,3773074415,0⟩,
  ⟨2884,3009,21,.off,3779581446,0⟩,
  ⟨3009,3076,21,.off,3835543986,0⟩,
  ⟨3076,3203,21,.off,3899610160,0⟩,
  ⟨3203,3328,21,.off,3924133189,0⟩,
  ⟨3328,3396,21,.off,3951279689,0⟩,
  ⟨3396,3530,21,.off,4024410109,0⟩,
  ⟨3530,3531,21,.off,4052257467,0⟩,
  ⟨3531,3532,20,.off,4109414328,0⟩,
  ⟨3532,3534,20,.off,4104584085,0⟩,
  ⟨3534,3535,20,.off,4160133858,0⟩,
  ⟨3535,3536,20,.off,4179162617,0⟩,
  ⟨3536,3538,20,.off,4231666685,0⟩,
  ⟨3538,3539,20,.off,4256644119,0⟩,
  ⟨3539,3541,20,.off,4270953367,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 64288442089 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4337392670,0⟩,
  ⟨3542,3543,20,.off,4359824992,0⟩,
  ⟨3543,3544,20,.off,1282517517,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 9979735179 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154174855672 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87588840279) (y := 66586015393) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121191013312 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62061457720) (y := 59129555592) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275365868984 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154174855672) (y := 121191013312) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104240472654 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53903454262) (y := 50337018392) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 97381350916 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 49154899201) (y := 48226451715) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 201621823570 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104240472654) (y := 97381350916) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 476987692554 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275365868984) (y := 201621823570) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95682156275 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47768834362) (y := 47913321913) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 99635758536 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 49084779272) (y := 50550979264) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 195317914811 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95682156275) (y := 99635758536) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 106242272309 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 53120518624) (y := 53121753685) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 74268177268 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 64288442089) (y := 9979735179) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 180510449577 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 106242272309) (y := 74268177268) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 375828364388 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 195317914811) (y := 180510449577) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 852816056942 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 476987692554) (y := 375828364388) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 146573102574 ≤ params.sharpMainLo - ticks 852816056942 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 146573102574 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 852816056942) (amount := 146573102574)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G671
