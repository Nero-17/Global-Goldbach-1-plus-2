import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G668 and Blocks.VerifiedGroups.V668. -/
namespace Ideal.G668

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3212944556800000000,3251499891481600000,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,305062241148417237,101790631253260133,7856166568247807966895821⟩,
  ⟨1,5,591016994884745229,161235291237119396,7297762571975292204542932⟩,
  ⟨2,5,760693003412805556,182341485119028978,7162975400461236675699131⟩,
  ⟨2,6,1386209974187403808,286486525658166682,6740562032591294795126148⟩,
  ⟨2,7,2235615859627638268,420337198251036305,6401187190029119267144435⟩,
  ⟨2,8,3346317679867188409,586375423711570683,6149774105500466990128969⟩,
  ⟨2,9,4756093923518219176,786418241314557343,5969114908430549566902450⟩,
  ⟨2,10,6440392081155960582,1018745459826755496,5812878071542434459233831⟩,
  ⟨2,11,8449103693373413502,1285631352887783038,5692308362577152026332158⟩,
  ⟨2,12,10774547708055600269,1586447767193984954,5591016365839507954337285⟩,
  ⟨2,13,13405559628727321950,1920650649428395156,5500737004373179415156424⟩,
  ⟨2,14,16368285065620361962,2289163151778331154,5423689941169346613009897⟩,
  ⟨3,13,22429120818124154990,2799731038343033777,5316884007372474113565345⟩,
  ⟨3,14,27640441276340379613,3375585884136147643,5221283593842714383008607⟩,
  ⟨3,15,33500870203165568358,4009748435329999969,5140336442742530666989335⟩,
  ⟨4,15,60089959905012118505,6253842236587964716,5068122547690051801854910⟩,
  ⟨5,15,106757538415988689560,9762726670912822009,5032922796022784836509792⟩,
  ⟨6,15,188411104543413390909,15237790413860679112,5016754314486904929456988⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8674523656,156806268⟩,
  ⟨35,66,17,.progression 14,8388582892,147181313⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7628040790,123020380⟩,
  ⟨70,72,17,.progression 14,7192035732,110171498⟩,
  ⟨72,75,17,.progression 14,6994347931,104622496⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6458208535,90292550⟩,
  ⟨79,80,17,.progression 14,6145329270,82466740⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5726462909,72443823⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 12,5251527370,61888719⟩,
  ⟨84,85,17,.progression 11,9988674295,112871863⟩,
  ⟨85,86,17,.progression 11,9432208525,101506736⟩,
  ⟨86,87,17,.progression 10,4506655127,46653229⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87596522647 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7893907733,73020829⟩,
  ⟨90,91,17,.progression 9,3715889377,32660369⟩,
  ⟨91,92,17,.progression 8,3661636945,31784543⟩,
  ⟨92,93,16,.progression 8,6788234818,55231355⟩,
  ⟨93,94,16,.progression 8,3242493668,25397127⟩,
  ⟨94,95,16,.progression 7,3123319973,23712553⟩,
  ⟨95,96,16,.progression 7,5989961216,43891537⟩,
  ⟨96,97,16,.progression 7,5655895865,39501741⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 7,10444764429,68403980⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2412927471,14793702⟩,
  ⟨129,130,16,.progression 5,6751577607,39132407⟩,
  ⟨130,131,16,.progression 5,6430313384,35764419⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66594217048 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2029814613,10790560⟩,
  ⟨132,133,16,.progression 5,3920340359,20260457⟩,
  ⟨133,134,16,.progression 5,5615767245,27977138⟩,
  ⟨134,135,16,.progression 5,3615680844,17527243⟩,
  ⟨135,136,16,.progression 4,1740040550,8185173⟩,
  ⟨136,137,16,.progression 4,6541465806,29249223⟩,
  ⟨137,138,16,.progression 4,1542162803,6579109⟩,
  ⟨138,139,16,.progression 4,4448883526,18408785⟩,
  ⟨139,140,16,.progression 4,4260932960,17060703⟩,
  ⟨140,141,16,.progression 3,4052836377,15621378⟩,
  ⟨141,142,16,.progression 3,3877135199,14411790⟩,
  ⟨142,143,16,.progression 3,3686889147,13164148⟩,
  ⟨143,144,16,.progression 3,4691476543,16151904⟩,
  ⟨144,145,16,.progression 3,5575771858,18476547⟩,
  ⟨145,146,16,.progression 2,3166738296,10045319⟩,
  ⟨146,147,16,.progression 2,3055508045,9409167⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62074762815 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 2,2914509186,8638372⟩,
  ⟨148,149,15,.progression 2,2772541986,7902718⟩,
  ⟨149,150,15,.progression 1,4433300165,12225152⟩,
  ⟨150,151,15,.progression 1,5061369861,13425222⟩,
  ⟨151,152,15,.progression 1,3999500043,10190829⟩,
  ⟨152,153,15,.progression 1,3836793425,9482928⟩,
  ⟨153,154,15,.progression 1,2921612879,6972909⟩,
  ⟨154,155,15,.progression 0,4168699916,9584986⟩,
  ⟨155,156,15,.progression 0,2669647634,5943866⟩,
  ⟨156,157,15,.progression 0,4422909925,9436602⟩,
  ⟨157,158,15,.progression 0,3022822441,6237859⟩,
  ⟨158,159,15,.progression 0,3479949638,6965430⟩,
  ⟨159,160,15,.progression 0,3309928427,6394072⟩,
  ⟨160,161,15,.progression 0,3679602611,6878684⟩,
  ⟨161,162,15,.progression 21,4505959914,8159660⟩,
  ⟨162,163,15,.progression 21,3811717911,6633168⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59145938419 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2735261310,4597982⟩,
  ⟨192,193,15,.progression 21,3471936159,5621950⟩,
  ⟨193,194,15,.progression 21,3317535174,5194914⟩,
  ⟨194,195,15,.progression 21,3590970950,5469900⟩,
  ⟨195,196,15,.progression 21,2266865006,3326559⟩,
  ⟨196,197,15,.progression 21,5030094736,7143857⟩,
  ⟨197,198,15,.progression 21,3082180009,4249601⟩,
  ⟨198,199,15,.progression 21,4254736907,5713350⟩,
  ⟨199,200,14,.progression 21,3108787959,4060177⟩,
  ⟨200,201,14,.progression 21,2975873683,3805625⟩,
  ⟨201,202,14,.progression 21,3118021875,3902742⟩,
  ⟨202,256,14,.progression 21,2977571879,3659343⟩,
  ⟨256,257,14,.progression 20,3873952938,4629320⟩,
  ⟨257,258,14,.progression 20,2720419992,3164348⟩,
  ⟨258,260,14,.progression 20,3523898801,3977174⟩,
  ⟨260,261,14,.progression 20,3808186662,4187241⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53928998123 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2779717904,2984698⟩,
  ⟨262,264,14,.progression 20,2852040725,2993639⟩,
  ⟨264,265,14,.progression 20,4478796771,4611704⟩,
  ⟨265,266,14,.progression 20,2780438255,2809783⟩,
  ⟨266,267,14,.progression 20,3184025244,3168036⟩,
  ⟨267,269,14,.progression 20,2529510595,2483023⟩,
  ⟨269,270,14,.progression 20,3391645828,3295899⟩,
  ⟨270,271,14,.progression 20,3382063522,3257145⟩,
  ⟨271,273,14,.progression 20,3238372653,3101225⟩,
  ⟨273,274,14,.progression 20,3365377944,3210874⟩,
  ⟨274,275,14,.progression 19,3079068694,2888541⟩,
  ⟨275,277,14,.progression 19,3072602035,2835943⟩,
  ⟨277,278,14,.progression 19,3053339028,2776504⟩,
  ⟨278,279,14,.progression 19,3034584388,2726351⟩,
  ⟨279,281,14,.progression 19,3337646344,2968089⟩,
  ⟨281,282,14,.progression 19,2769751912,2445927⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50377539223 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3254035433,2859176⟩,
  ⟨283,284,14,.progression 19,3016827054,2644454⟩,
  ⟨284,286,14,.progression 19,3076739492,2696763⟩,
  ⟨286,287,14,.progression 19,3381403885,2971091⟩,
  ⟨287,288,14,.progression 19,2889019760,2551253⟩,
  ⟨288,290,14,.progression 19,3254541832,2894459⟩,
  ⟨290,291,13,.progression 19,2570361429,2308261⟩,
  ⟨291,320,13,.progression 19,3426256651,3115546⟩,
  ⟨320,322,13,.progression 19,2845979593,2627371⟩,
  ⟨322,323,13,.progression 19,2863542625,2686706⟩,
  ⟨323,325,13,.progression 19,3391268388,3242675⟩,
  ⟨325,326,12,.progression 19,3298002693,3224776⟩,
  ⟨326,327,12,.progression 19,3095577899,3098495⟩,
  ⟨327,328,11,.progression 19,2904512133,2982143⟩,
  ⟨328,330,11,.progression 19,2941832907,3104263⟩,
  ⟨330,331,11,.progression 19,2966438268,3225182⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49222572656 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2883885008,3235497⟩,
  ⟨332,334,10,.progression 19,3281676530,3802248⟩,
  ⟨334,335,10,.progression 19,3046495817,3651722⟩,
  ⟨335,336,10,.progression 19,2955419639,3670261⟩,
  ⟨336,340,10,.progression 19,2865686523,3692356⟩,
  ⟨340,341,10,.progression 19,3259435925,4356434⟩,
  ⟨341,345,9,.progression 19,3116388440,4328991⟩,
  ⟨345,349,9,.progression 19,2795107989,4042979⟩,
  ⟨349,352,9,.progression 19,3022084430,4548128⟩,
  ⟨352,384,9,.progression 19,3058393382,4792268⟩,
  ⟨384,389,8,.progression 19,2791894988,4570010⟩,
  ⟨389,394,8,.progression 19,3068530447,5234006⟩,
  ⟨394,398,8,.progression 19,3102970916,5535798⟩,
  ⟨398,402,8,.progression 19,3105733091,5788582⟩,
  ⟨402,407,8,.progression 19,3047524280,5940607⟩,
  ⟨407,411,8,.progression 19,2817610236,5733770⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48291761298 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3008717638,6407794⟩,
  ⟨418,452,7,.progression 19,2856258143,6360872⟩,
  ⟨452,458,7,.progression 19,3150687686,7351750⟩,
  ⟨458,463,7,.progression 19,2842354246,6947580⟩,
  ⟨463,470,7,.progression 19,2902168827,7426855⟩,
  ⟨470,475,7,.progression 18,3259423318,8736906⟩,
  ⟨475,482,7,.progression 18,2932942393,8216153⟩,
  ⟨482,516,7,.progression 18,2983058247,8739211⟩,
  ⟨516,522,6,.progression 18,2908011329,8901678⟩,
  ⟨522,528,6,.progression 18,2928349156,9380198⟩,
  ⟨528,533,6,.geometry,3218598233,10442757⟩,
  ⟨533,540,6,.geometry,2826106528,8693425⟩,
  ⟨540,546,6,.geometry,2890500920,8433182⟩,
  ⟨546,581,6,.geometry,3025154261,8364046⟩,
  ⟨581,589,5,.geometry,3025749225,7928696⟩,
  ⟨589,596,5,.geometry,2954900358,7343867⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47842655478 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3064075993,7221983⟩,
  ⟨604,611,5,.geometry,3013000442,6740413⟩,
  ⟨611,647,5,.geometry,2891678032,6128377⟩,
  ⟨647,654,5,.geometry,2945723452,5920059⟩,
  ⟨654,662,5,.geometry,2901154124,5529195⟩,
  ⟨662,674,5,.geometry,3083325014,5566025⟩,
  ⟨674,716,5,.geometry,2970275186,5077336⟩,
  ⟨716,728,5,.geometry,3046289015,4929430⟩,
  ⟨728,769,5,.geometry,2995355801,4590536⟩,
  ⟨769,782,4,.geometry,2954125214,4288820⟩,
  ⟨782,795,4,.geometry,3080825692,4240508⟩,
  ⟨795,837,4,.geometry,2986220735,3897311⟩,
  ⟨837,852,4,.geometry,2999574443,3709418⟩,
  ⟨852,866,4,.geometry,3006226239,3520627⟩,
  ⟨866,910,4,.geometry,2995371610,3322201⟩,
  ⟨910,924,4,.geometry,2987169074,3137084⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 47998209389 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3088555717,3071119⟩,
  ⟨968,981,4,.geometry,3033590751,2853728⟩,
  ⟨981,1024,4,.geometry,3082502826,2742647⟩,
  ⟨1024,1037,3,.geometry,2986342137,2516572⟩,
  ⟨1037,1051,3,.geometry,3137051404,2504373⟩,
  ⟨1051,1097,3,.geometry,3008059551,2275837⟩,
  ⟨1097,1155,3,.geometry,2990733035,2144071⟩,
  ⟨1155,1182,3,.geometry,3095669661,2100713⟩,
  ⟨1182,1238,3,.geometry,3070858836,1973279⟩,
  ⟨1238,1291,3,.geometry,3096803834,1884535⟩,
  ⟨1291,1345,3,.geometry,3049090997,1755688⟩,
  ⟨1345,1372,3,.geometry,3149231025,1715420⟩,
  ⟨1372,1377,3,.geometry,3086455122,1589110⟩,
  ⟨1377,1410,2,.geometry,3067750775,1498233⟩,
  ⟨1410,1415,2,.geometry,3142041882,1453674⟩,
  ⟨1415,1420,2,.geometry,3064352620,1344207⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49182513379 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3147899742,1308211⟩,
  ⟨1425,1429,2,.geometry,3077576744,1211801⟩,
  ⟨1429,1433,2,.geometry,3073202507,1145863⟩,
  ⟨1433,1439,1,.geometry,3177114275,1121569⟩,
  ⟨1439,1443,1,.geometry,3187698730,1066149⟩,
  ⟨1443,1476,1,.geometry,3148020689,996801⟩,
  ⟨1476,1480,1,.geometry,3140047444,941486⟩,
  ⟨1480,1485,1,.geometry,3107397484,881693⟩,
  ⟨1485,1490,1,.geometry,3134243561,842142⟩,
  ⟨1490,1495,1,.geometry,3198442949,812651⟩,
  ⟨1495,1499,1,.geometry,3203670978,769875⟩,
  ⟨1499,1539,1,.geometry,3147629267,715013⟩,
  ⟨1539,1544,1,.geometry,3220285386,691690⟩,
  ⟨1544,1549,1,.geometry,3232057138,655828⟩,
  ⟨1549,1554,0,.geometry,3238045937,621206⟩,
  ⟨1554,1600,0,.geometry,3213012876,583762⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50660711447 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3264833077,561907⟩,
  ⟨1605,1610,0,.geometry,3236511798,527534⟩,
  ⟨1610,1615,0,.geometry,3239014232,499579⟩,
  ⟨1615,1666,0,.geometry,3272072501,477624⟩,
  ⟨1666,1671,0,.geometry,3291245378,454507⟩,
  ⟨1671,1676,0,.geometry,3268538750,426840⟩,
  ⟨1676,1729,0,.geometry,3321152584,410112⟩,
  ⟨1729,1734,0,.geometry,3312035647,386558⟩,
  ⟨1734,1739,0,.geometry,3335856164,367826⟩,
  ⟨1739,1795,0,.geometry,3339509306,347819⟩,
  ⟨1795,1800,0,.geometry,3349517453,329362⟩,
  ⟨1800,1856,0,.geometry,3372700460,312943⟩,
  ⟨1856,1861,0,.geometry,3368364854,294945⟩,
  ⟨1861,1920,21,.geometry,3430990483,284147⟩,
  ⟨1920,1925,21,.geometry,3450879102,270558⟩,
  ⟨1925,1985,21,.geometry,3392990122,251883⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 53252416055 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3446255741,242130⟩,
  ⟨1991,2051,21,.geometry,3431776951,228094⟩,
  ⟨2051,2058,21,.geometry,3471745113,218246⟩,
  ⟨2058,2116,21,.geometry,1979727117,119026⟩,
  ⟨2116,2122,21,.off,1518103331,0⟩,
  ⟨2122,2180,21,.off,3448357947,0⟩,
  ⟨2180,2184,21,.off,3510186452,0⟩,
  ⟨2184,2244,21,.off,3516156703,0⟩,
  ⟨2244,2306,21,.off,3529015212,0⟩,
  ⟨2306,2369,21,.off,3587885222,0⟩,
  ⟨2369,2433,21,.off,3577518946,0⟩,
  ⟨2433,2497,21,.off,3599164687,0⟩,
  ⟨2497,2561,21,.off,3622354580,0⟩,
  ⟨2561,2625,21,.off,3639322080,0⟩,
  ⟨2625,2689,21,.off,3686955746,0⟩,
  ⟨2689,2754,21,.off,3719809905,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 53285143229 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3751750787,0⟩,
  ⟨2819,2884,21,.off,3789628837,0⟩,
  ⟨2884,3009,21,.off,3796820447,0⟩,
  ⟨3009,3076,21,.off,3853721694,0⟩,
  ⟨3076,3203,21,.off,3918802573,0⟩,
  ⟨3203,3328,21,.off,3944181779,0⟩,
  ⟨3328,3396,21,.off,3972225756,0⟩,
  ⟨3396,3530,21,.off,4046527843,0⟩,
  ⟨3530,3531,20,.off,4065633182,0⟩,
  ⟨3531,3532,20,.off,4123236348,0⟩,
  ⟨3532,3534,20,.off,4118982153,0⟩,
  ⟨3534,3535,20,.off,4175343344,0⟩,
  ⟨3535,3536,20,.off,4195082789,0⟩,
  ⟨3536,3538,20,.off,4248453662,0⟩,
  ⟨3538,3539,20,.off,4274223375,0⟩,
  ⟨3539,3541,20,.off,4289304635,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 64563919204 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4356775386,0⟩,
  ⟨3542,3543,20,.off,4380074479,0⟩,
  ⟨3543,3544,20,.off,1288624056,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 10025473921 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154190739695 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87596522647) (y := 66594217048) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121220701234 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62074762815) (y := 59145938419) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275411440929 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154190739695) (y := 121220701234) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104306537346 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53928998123) (y := 50377539223) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 97514333954 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 49222572656) (y := 48291761298) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 201820871300 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104306537346) (y := 97514333954) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 477232312229 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275411440929) (y := 201820871300) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95840864867 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47842655478) (y := 47998209389) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 99843224826 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 49182513379) (y := 50660711447) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 195684089693 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95840864867) (y := 99843224826) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 106537559284 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 53252416055) (y := 53285143229) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 74589393125 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 64563919204) (y := 10025473921) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 181126952409 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 106537559284) (y := 74589393125) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 376811042102 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 195684089693) (y := 181126952409) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 854043354331 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 477232312229) (y := 376811042102) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 145334777304 ≤ params.sharpMainLo - ticks 854043354331 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 145334777304 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 854043354331) (amount := 145334777304)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G668
