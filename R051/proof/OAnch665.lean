import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G665 and Blocks.VerifiedGroups.V665. -/
namespace Ideal.G665

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3100000000000000000,3137200000000000000,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,310569802323154099,103628348374018051,7856166568420895234773710⟩,
  ⟨1,5,601687152671144855,164146215862781874,7297762572136076700929500⟩,
  ⟨2,5,774426473687796313,185633458701489029,7162975400619051537587794⟩,
  ⟨2,6,1411236461060395700,291658722613685647,6740562032739803034615127⟩,
  ⟨2,7,2275977429702186192,427925920869284186,6401187190170150391201189⟩,
  ⟨2,8,3406731742115343922,596961782613946773,6149774105635958974513495⟩,
  ⟨2,9,4841959935733569357,800616151754314119,5969114908562061263118924⟩,
  ⟨2,10,6556666232797401304,1037137780909429454,5812878071670503941362311⟩,
  ⟨2,11,8601642910464445524,1308842003210863479,5692308362702565113470494⟩,
  ⟨2,12,10969070243768167646,1615089324742702716,5591016365962689373546878⟩,
  ⟨2,13,13647582173651075818,1955325869907847003,5500737004494371797106404⟩,
  ⟨2,14,16663796340429320313,2330491457384024717,5423689941288841492042632⟩,
  ⟨3,13,22834053772629909182,2850277081719845543,5316884007489615841463434⟩,
  ⟨3,14,28139458855358620614,3436528349031875206,5221283593957749840088465⟩,
  ⟨3,15,34105691342113748496,4082140002793653073,5140336442855782694313126⟩,
  ⟨4,15,61174817628209392627,6366748432445047661,5068122547801712810748927⟩,
  ⟨5,15,108684927611925167246,9938981889369794065,5032922796133670323551880⟩,
  ⟨6,15,191812658487262719398,15512891844918714662,5016754314597434192089822⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8674974051,156925277⟩,
  ⟨35,66,17,.progression 14,8389034285,147300826⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7628494891,123141285⟩,
  ⟨70,72,17,.progression 14,7192491482,110293257⟩,
  ⟨72,75,17,.progression 14,6994804501,104744671⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6458667373,90415893⟩,
  ⟨79,80,17,.progression 14,6145789525,82590816⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5726925192,72548135⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 12,5251992107,61975226⟩,
  ⟨84,85,17,.progression 11,9989606629,113007056⟩,
  ⟨85,86,17,.progression 11,9433144085,101642885⟩,
  ⟨86,87,17,.progression 10,4507124193,46710072⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87604343713 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7894853391,73115198⟩,
  ⟨90,91,17,.progression 9,3716363897,32707902⟩,
  ⟨91,92,17,.progression 8,3662111902,31822624⟩,
  ⟨92,93,16,.progression 8,6788795752,55308229⟩,
  ⟨93,94,16,.progression 8,3242774960,25435778⟩,
  ⟨94,95,16,.progression 7,3123601945,23742860⟩,
  ⟨95,96,16,.progression 7,5990526685,43952466⟩,
  ⟨96,97,16,.progression 7,5656463388,39563095⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10445905265,68500860⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2413214108,14817451⟩,
  ⟨129,130,16,.progression 5,6752441270,39184895⟩,
  ⟨130,131,16,.progression 5,6431179677,35817221⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66602200819 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2030104357,10808278⟩,
  ⟨132,133,16,.progression 5,3920921114,20296042⟩,
  ⟨133,134,16,.progression 5,5616640872,28030813⟩,
  ⟨134,135,16,.progression 5,3616264522,17563175⟩,
  ⟨135,136,16,.progression 4,1740333078,8197816⟩,
  ⟨136,137,16,.progression 4,6542640387,29300179⟩,
  ⟨137,138,16,.progression 4,1542457502,6591939⟩,
  ⟨138,139,16,.progression 4,4449769747,18447453⟩,
  ⟨139,140,16,.progression 4,4261821519,17099572⟩,
  ⟨140,141,16,.progression 3,4053727644,15647283⟩,
  ⟨141,142,16,.progression 3,3878028868,14437834⟩,
  ⟨142,143,16,.progression 3,3687785537,13190352⟩,
  ⟨143,144,16,.progression 3,4692675105,16187039⟩,
  ⟨144,145,16,.progression 3,5577274614,18520732⟩,
  ⟨145,146,16,.progression 2,3167642918,10061644⟩,
  ⟨146,147,16,.progression 2,3056414616,9425565⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62088308116 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 2,2915046618,8654864⟩,
  ⟨148,149,15,.progression 1,2773081142,7917491⟩,
  ⟨149,150,15,.progression 1,4434201146,12248991⟩,
  ⟨150,151,15,.progression 1,5062454478,13454005⟩,
  ⟨151,152,15,.progression 1,4000406948,10214972⟩,
  ⟨152,153,15,.progression 1,3837702725,9507194⟩,
  ⟨153,154,15,.progression 1,2922342596,6992439⟩,
  ⟨154,155,15,.progression 0,4169797951,9602856⟩,
  ⟨155,156,15,.progression 0,2670381514,5955839⟩,
  ⟨156,157,15,.progression 0,4424198638,9457699⟩,
  ⟨157,158,15,.progression 0,3023745502,6253010⟩,
  ⟨158,159,15,.progression 0,3481060191,6983705⟩,
  ⟨159,160,15,.progression 0,3311042457,6412460⟩,
  ⟨160,161,15,.progression 0,3680906227,6900264⟩,
  ⟨161,162,15,.progression 21,4507641074,8175252⟩,
  ⟨162,163,15,.progression 21,3813216873,6647116⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59162604237 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2736388610,4608502⟩,
  ⟨192,193,15,.progression 21,3473443802,5636065⟩,
  ⟨193,194,15,.progression 21,3319047054,5209110⟩,
  ⟨194,195,15,.progression 21,3592675861,5485948⟩,
  ⟨195,196,15,.progression 21,2268005433,3337331⟩,
  ⟨196,197,15,.progression 21,5032763955,7169149⟩,
  ⟨197,198,15,.progression 21,3083900988,4265957⟩,
  ⟨198,199,15,.progression 21,4257229674,5737108⟩,
  ⟨199,200,14,.progression 21,3109930509,4078568⟩,
  ⟨200,201,14,.progression 21,2977019479,3824113⟩,
  ⟨201,202,14,.progression 21,3119286229,3923198⟩,
  ⟨202,256,14,.progression 21,2978840006,3679912⟩,
  ⟨256,257,14,.progression 20,3875687453,4645293⟩,
  ⟨257,258,14,.progression 20,2721695526,3176126⟩,
  ⟨258,260,14,.progression 20,3525643921,3993338⟩,
  ⟨260,261,14,.progression 20,3810170515,4205669⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53954704402 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2781239501,2998871⟩,
  ⟨262,264,14,.progression 20,2853684454,3008994⟩,
  ⟨264,265,14,.progression 20,4481504982,4637070⟩,
  ⟨265,266,14,.progression 20,2782210048,2826426⟩,
  ⟨266,267,14,.progression 20,3186157747,3188121⟩,
  ⟨267,269,14,.progression 20,2531293099,2499859⟩,
  ⟨269,270,14,.progression 20,3394148204,3319592⟩,
  ⟨270,271,14,.progression 20,3384693298,3282114⟩,
  ⟨271,273,14,.progression 20,3241009694,3126325⟩,
  ⟨273,274,14,.progression 19,3368263599,3235243⟩,
  ⟨274,275,14,.progression 19,3081842264,2905431⟩,
  ⟨275,277,14,.progression 19,3075504411,2853666⟩,
  ⟨277,278,14,.progression 19,3056371391,2795074⟩,
  ⟨278,279,14,.progression 19,3037747142,2745773⟩,
  ⟨279,281,14,.progression 19,3341306790,2990631⟩,
  ⟨281,282,14,.progression 19,2772933057,2465569⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50418788440 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3257962273,2883490⟩,
  ⟨283,284,14,.progression 19,3020641825,2668136⟩,
  ⟨284,286,14,.progression 19,3080811469,2722105⟩,
  ⟨286,287,14,.progression 19,3386106787,3000440⟩,
  ⟨287,288,14,.progression 19,2893240026,2577662⟩,
  ⟨288,290,14,.progression 19,3259520634,2925693⟩,
  ⟨290,291,13,.progression 19,2573795410,2334166⟩,
  ⟨291,320,13,.progression 19,3431057053,3151850⟩,
  ⟨320,322,13,.progression 19,2850166055,2659113⟩,
  ⟨322,323,13,.progression 19,2867950391,2720206⟩,
  ⟨323,325,13,.progression 19,3396741146,3284372⟩,
  ⟨325,326,12,.progression 19,3302595525,3267513⟩,
  ⟨326,327,12,.progression 19,3100096787,3140644⟩,
  ⟨327,328,11,.progression 19,2907964565,3023693⟩,
  ⟨328,330,11,.progression 19,2945499102,3148482⟩,
  ⟨330,331,11,.progression 19,2970319795,3272102⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49291248510 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2887800411,3283490⟩,
  ⟨332,334,10,.progression 19,3285601328,3859631⟩,
  ⟨334,335,10,.progression 19,3050318113,3707724⟩,
  ⟨335,336,10,.progression 19,2959310510,3727386⟩,
  ⟨336,340,10,.progression 19,2869646424,3750617⟩,
  ⟨340,341,10,.progression 19,3264155504,4426013⟩,
  ⟨341,345,9,.progression 19,3120254069,4398917⟩,
  ⟨345,349,9,.progression 19,2798748851,4108973⟩,
  ⟨349,352,9,.progression 19,3026210040,4623054⟩,
  ⟨352,384,9,.progression 19,3062768714,4871882⟩,
  ⟨384,389,8,.progression 19,2795252086,4646553⟩,
  ⟨389,394,8,.progression 19,3072394427,5322265⟩,
  ⟨394,398,8,.progression 19,3107076954,5629768⟩,
  ⟨398,402,8,.progression 19,3110043652,5887417⟩,
  ⟨402,407,8,.progression 19,3051963516,6042583⟩,
  ⟨407,411,8,.progression 19,2821907220,5832654⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48357570746 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3012475653,6518792⟩,
  ⟨418,452,7,.progression 19,2859996594,6471481⟩,
  ⟨452,458,7,.progression 19,3155016534,7480055⟩,
  ⟨458,463,7,.progression 19,2846451309,7069228⟩,
  ⟨463,470,7,.progression 19,2906553791,7557273⟩,
  ⟨470,475,7,.progression 18,3264590191,8886841⟩,
  ⟨475,482,7,.progression 18,2937815907,8357834⟩,
  ⟨482,516,7,.progression 18,2988255465,8890578⟩,
  ⟨516,522,6,.progression 18,2912040078,9056462⟩,
  ⟨522,528,6,.progression 18,2932602305,9543885⟩,
  ⟨528,533,6,.geometry,3223503930,10433990⟩,
  ⟨533,540,6,.geometry,2830622515,8686127⟩,
  ⟨540,546,6,.geometry,2895339816,8426102⟩,
  ⟨546,581,6,.geometry,3030461460,8357024⟩,
  ⟨581,589,5,.geometry,3029812897,7922039⟩,
  ⟨589,596,5,.geometry,2959063898,7337702⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47915597756 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3068604187,7215919⟩,
  ⟨604,611,5,.geometry,3017665372,6734754⟩,
  ⟨611,647,5,.geometry,2896374518,6123232⟩,
  ⟨647,654,5,.geometry,2950735667,5915089⟩,
  ⟨654,662,5,.geometry,2906323311,5524553⟩,
  ⟨662,674,5,.geometry,3089081305,5561352⟩,
  ⟨674,716,5,.geometry,2976084054,5073073⟩,
  ⟨716,728,5,.geometry,3052528270,4925292⟩,
  ⟨728,769,4,.geometry,3001281411,4586682⟩,
  ⟨769,782,4,.geometry,2958774631,4285219⟩,
  ⟨782,795,4,.geometry,3085907966,4236948⟩,
  ⟨795,837,4,.geometry,2991381417,3894040⟩,
  ⟨837,852,4,.geometry,3005005716,3706304⟩,
  ⟨852,866,4,.geometry,3011929688,3517671⟩,
  ⟨866,910,4,.geometry,3001322919,3319412⟩,
  ⟨910,924,4,.geometry,2993382448,3134450⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 48084136870 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3095278110,3068540⟩,
  ⟨968,981,4,.geometry,3040501047,2851333⟩,
  ⟨981,1024,4,.geometry,3089849012,2740344⟩,
  ⟨1024,1037,3,.geometry,2991274714,2514460⟩,
  ⟨1037,1051,3,.geometry,3142483696,2502270⟩,
  ⟨1051,1097,3,.geometry,3013516307,2273926⟩,
  ⟨1097,1155,3,.geometry,2996414711,2142271⟩,
  ⟨1155,1182,3,.geometry,3101831166,2098950⟩,
  ⟨1182,1238,3,.geometry,3077257228,1971622⟩,
  ⟨1238,1291,3,.geometry,3103554511,1882953⟩,
  ⟨1291,1345,3,.geometry,3056046219,1754214⟩,
  ⟨1345,1372,3,.geometry,3156745449,1713980⟩,
  ⟨1372,1377,2,.geometry,3092142711,1587776⟩,
  ⟨1377,1410,2,.geometry,3072657012,1496975⟩,
  ⟨1410,1415,2,.geometry,3147311933,1452454⟩,
  ⟨1415,1420,2,.geometry,3069736543,1343078⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49279995515 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3153694603,1307113⟩,
  ⟨1425,1429,2,.geometry,3083509574,1210784⟩,
  ⟨1429,1433,2,.geometry,3079406583,1144901⟩,
  ⟨1433,1439,1,.geometry,3182873093,1120627⟩,
  ⟨1439,1443,1,.geometry,3193750924,1065254⟩,
  ⟨1443,1476,1,.geometry,3154282099,995964⟩,
  ⟨1476,1480,1,.geometry,3146586123,940695⟩,
  ⟨1480,1485,1,.geometry,3114171847,880953⟩,
  ⟨1485,1490,1,.geometry,3141389455,841435⟩,
  ⟨1490,1495,1,.geometry,3206074032,811968⟩,
  ⟨1495,1499,1,.geometry,3211663750,769228⟩,
  ⟨1499,1539,1,.geometry,3155839987,714413⟩,
  ⟨1539,1544,1,.geometry,3229061073,691109⟩,
  ⟨1544,1549,1,.geometry,3241259392,655277⟩,
  ⟨1549,1554,0,.geometry,3243887839,620685⟩,
  ⟨1554,1600,0,.geometry,3219087205,583272⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50770891257 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3271296484,561435⟩,
  ⟨1605,1610,0,.geometry,3243219504,527091⟩,
  ⟨1610,1615,0,.geometry,3246043004,499160⟩,
  ⟨1615,1666,0,.geometry,3279502445,477223⟩,
  ⟨1666,1671,0,.geometry,3299063644,454125⟩,
  ⟨1671,1676,0,.geometry,3276659522,426482⟩,
  ⟨1676,1729,0,.geometry,3329778359,409768⟩,
  ⟨1729,1734,0,.geometry,3321025787,386234⟩,
  ⟨1734,1739,0,.geometry,3345316838,367518⟩,
  ⟨1739,1795,0,.geometry,3349400030,347527⟩,
  ⟨1795,1800,0,.geometry,3359874528,329086⟩,
  ⟨1800,1856,0,.geometry,3383585212,312681⟩,
  ⟨1856,1861,21,.geometry,3379625540,294698⟩,
  ⟨1861,1920,21,.geometry,3437737548,283909⟩,
  ⟨1920,1925,21,.geometry,3457986430,270331⟩,
  ⟨1925,1985,21,.geometry,3400304133,251671⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 53386617947 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3454029932,241927⟩,
  ⟨1991,2051,21,.geometry,3439876956,227902⟩,
  ⟨2051,2058,21,.geometry,3480315490,218063⟩,
  ⟨2058,2113,21,.geometry,1136933114,68577⟩,
  ⟨2113,2122,21,.off,2370021027,0⟩,
  ⟨2122,2180,21,.off,3457660772,0⟩,
  ⟨2180,2184,21,.off,3520080888,0⟩,
  ⟨2184,2244,21,.off,3526508741,0⟩,
  ⟨2244,2306,21,.off,3539863182,0⟩,
  ⟨2306,2369,21,.off,3599395121,0⟩,
  ⟨2369,2433,21,.off,3589493027,0⟩,
  ⟨2433,2497,21,.off,3611726299,0⟩,
  ⟨2497,2561,21,.off,3635532317,0⟩,
  ⟨2561,2625,21,.off,3653115673,0⟩,
  ⟨2625,2689,21,.off,3701510774,0⟩,
  ⟨2689,2754,21,.off,3735097681,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 53451917463 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3767793502,0⟩,
  ⟨2819,2884,21,.off,3806482132,0⟩,
  ⟨2884,3009,21,.off,3814370680,0⟩,
  ⟨3009,3076,21,.off,3872227581,0⟩,
  ⟨3076,3203,21,.off,3938341484,0⟩,
  ⟨3203,3328,21,.off,3964592324,0⟩,
  ⟨3328,3396,21,.off,3993549982,0⟩,
  ⟨3396,3530,21,.off,4069044889,0⟩,
  ⟨3530,3531,20,.off,4078934890,0⟩,
  ⟨3531,3532,20,.off,4137307909,0⟩,
  ⟨3532,3534,20,.off,4133640163,0⟩,
  ⟨3534,3535,20,.off,4190827421,0⟩,
  ⟨3535,3536,20,.off,4211290383,0⟩,
  ⟨3536,3538,20,.off,4265543710,0⟩,
  ⟨3538,3539,20,.off,4292120005,0⟩,
  ⟨3539,3541,20,.off,4307987215,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 64844054270 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4376508036,0⟩,
  ⟨3542,3543,20,.off,4400689549,0⟩,
  ⟨3543,3544,20,.off,1294840841,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 10072038426 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154206544532 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87604343713) (y := 66602200819) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121250912353 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62088308116) (y := 59162604237) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275457456885 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154206544532) (y := 121250912353) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104373492842 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53954704402) (y := 50418788440) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 97648819256 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 49291248510) (y := 48357570746) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 202022312098 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104373492842) (y := 97648819256) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 477479768983 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275457456885) (y := 202022312098) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95999734626 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47915597756) (y := 48084136870) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 100050886772 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 49279995515) (y := 50770891257) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 196050621398 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95999734626) (y := 100050886772) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 106838535410 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 53386617947) (y := 53451917463) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 74916092696 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 64844054270) (y := 10072038426) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 181754628106 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 106838535410) (y := 74916092696) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 377805249504 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 196050621398) (y := 181754628106) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 855285018487 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 477479768983) (y := 377805249504) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 144081886173 ≤ params.sharpMainLo - ticks 855285018487 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 144081886173 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 855285018487) (amount := 144081886173)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G665
