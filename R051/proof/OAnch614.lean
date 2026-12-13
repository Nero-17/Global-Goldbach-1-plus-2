import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G614 and Blocks.VerifiedGroups.V614. -/
namespace Ideal.G614

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨632659509248000000,657965889617920000,53,3079677⟩
def heads : Array DesignQuote := #[
  ⟨1,4,674251479750863395,224978613450568512,7705086453722306577678353⟩,
  ⟨1,5,1306271404937721558,356363761725506816,7157420995001848512108078⟩,
  ⟨2,5,1681290928470523558,403012870551215248,7025225884276220703177322⟩,
  ⟨2,6,3063814498698370701,633195221616043956,6610935849770012123403256⟩,
  ⟨2,7,4941179488497399142,929033240877815148,6278087445978699247345460⟩,
  ⟨2,8,7396063253414280263,1296012493132992669,6031509228083007116726241⟩,
  ⟨2,9,10511964172284118546,1738149015727978487,5854324246070306300001912⟩,
  ⟨2,10,14234616061976917033,2251640825771425308,5701091963503322785484819⟩,
  ⟨2,11,18674289683672361295,2841514544316260582,5582840902606476604977534⟩,
  ⟨2,12,23814008309149961046,3506381821004983476,5483496828731045103713696⟩,
  ⟨2,13,29629096068528826469,4245040184064040735,5394953608695926583532372⟩,
  ⟨2,14,36177340243008760283,5059529993166512792,5319388219668878042392444⟩,
  ⟨3,13,49573056918764476467,6187991952557642990,5214636245977084316650485⟩,
  ⟨3,14,61091167271238744260,7460751765128078719,5120874301794847947471332⟩,
  ⟨4,14,108317042979896751263,11483325331059943467,5056818609796270586163484⟩,
  ⟨5,14,189569252490753756380,17640864493393001540,5026351457051529830782592⟩,
  ⟨6,14,328034428003468416083,26988850395877757216,5012755515957108770532055⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9683227194,197784637⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8686300824,161786837⟩,
  ⟨35,66,16,.progression 13,8400630229,152222225⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 12,7640810159,128127069⟩,
  ⟨70,72,16,.progression 11,7205223154,114930401⟩,
  ⟨72,75,16,.progression 11,7007727985,109193344⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,15,.progression 10,6471667121,94243756⟩,
  ⟨79,80,15,.progression 10,6158201546,86030680⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 9,5738551381,75525928⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 8,5262728454,64407339⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73439320263 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 8,10010117129,117442347⟩,
  ⟨85,86,15,.progression 8,9452614665,105754956⟩,
  ⟨86,87,15,.progression 7,4516468613,48632291⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7911458217,76335712⟩,
  ⟨90,91,15,.progression 6,3724237179,34196983⟩,
  ⟨91,92,15,.progression 6,3669884734,33280489⟩,
  ⟨92,93,15,.progression 6,6803816934,57998697⟩,
  ⟨93,94,15,.progression 5,3250519627,26688111⟩,
  ⟨94,95,15,.progression 5,3131531983,24918451⟩,
  ⟨95,96,15,.progression 5,6006788624,46174507⟩,
  ⟨96,97,15,.progression 5,5673251447,41625127⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10480866845,72267576⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75316871244 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 4,2422275889,15662173⟩,
  ⟨129,130,15,.progression 4,6780426928,41478997⟩,
  ⟨130,131,15,.progression 4,6459699940,38050513⟩,
  ⟨131,132,15,.progression 4,2039802325,11532638⟩,
  ⟨132,133,15,.progression 3,3940554416,21679393⟩,
  ⟨133,134,14,.progression 3,5645552231,29924633⟩,
  ⟨134,135,14,.progression 3,3634940954,18741312⟩,
  ⟨135,136,14,.progression 3,1749355248,8754673⟩,
  ⟨136,137,14,.progression 3,6576779111,31422857⟩,
  ⟨137,138,14,.progression 2,1550558625,7075712⟩,
  ⟨138,139,14,.progression 2,4473247898,19767682⟩,
  ⟨139,140,14,.progression 2,4284427174,18286643⟩,
  ⟨140,141,14,.progression 1,4075368289,16723282⟩,
  ⟨141,142,14,.progression 1,3898855709,15440300⟩,
  ⟨142,143,14,.progression 1,3707732246,14117102⟩,
  ⟨143,144,14,.progression 1,4718234084,17337896⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66283806873 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5607891918,19855761⟩,
  ⟨145,146,14,.progression 1,3185189964,10847102⟩,
  ⟨146,147,14,.progression 0,3073450117,10185620⟩,
  ⟨147,148,14,.progression 0,2932361202,9357321⟩,
  ⟨148,149,14,.progression 0,2790790721,8566867⟩,
  ⟨149,150,14,.progression 0,4464244021,13280610⟩,
  ⟨150,151,14,.progression 0,5099239011,14625607⟩,
  ⟨151,152,14,.progression 0,4031686639,11138465⟩,
  ⟨152,153,14,.progression 0,3869454146,10393364⟩,
  ⟨153,154,14,.progression 20,2948176866,7667691⟩,
  ⟨154,155,14,.progression 20,4209183245,10516960⟩,
  ⟨155,156,14,.progression 20,2696966923,6529464⟩,
  ⟨156,157,14,.progression 20,4471479416,10384293⟩,
  ⟨157,158,14,.progression 20,3057937662,6874730⟩,
  ⟨158,159,13,.progression 20,3521044592,7688332⟩,
  ⟨159,160,13,.progression 20,3349288873,7071674⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59473369177 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,13,.progression 20,3723668569,7623302⟩,
  ⟨161,162,13,.progression 20,4560326050,9064573⟩,
  ⟨162,163,13,.progression 20,3858074985,7455460⟩,
  ⟨163,192,13,.progression 20,2768774512,5225968⟩,
  ⟨192,193,13,.progression 20,3514844388,6475023⟩,
  ⟨193,194,13,.progression 20,3358879165,6061733⟩,
  ⟨194,195,13,.progression 20,3636053578,6457551⟩,
  ⟨195,196,13,.progression 19,2295635640,3957590⟩,
  ⟨196,197,13,.progression 19,5094610881,8508208⟩,
  ⟨197,198,13,.progression 19,3122129361,5066821⟩,
  ⟨198,199,13,.progression 19,4310457785,6819690⟩,
  ⟨199,200,13,.progression 19,3150481753,4852944⟩,
  ⟨200,201,13,.progression 19,3018226154,4554159⟩,
  ⟨201,202,13,.progression 19,3165388551,4676965⟩,
  ⟨202,256,13,.progression 19,3025651025,4391437⟩,
  ⟨256,257,13,.progression 19,3940472440,5628044⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56640494305 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2769827374,3905528⟩,
  ⟨258,260,13,.progression 19,3592251414,5001411⟩,
  ⟨260,261,13,.progression 19,3886645259,5361604⟩,
  ⟨261,262,13,.progression 19,2840434075,3892464⟩,
  ⟨262,264,13,.progression 19,2918206649,3981700⟩,
  ⟨264,265,13,.progression 18,4588653968,6165249⟩,
  ⟨265,266,13,.progression 18,2852882848,3763006⟩,
  ⟨266,267,13,.progression 18,3271840301,4250273⟩,
  ⟨267,269,13,.progression 18,2603418136,3337473⟩,
  ⟨269,270,13,.progression 18,3496011988,4437774⟩,
  ⟨270,271,13,.progression 18,3492441752,4394539⟩,
  ⟨271,273,13,.progression 18,3349642836,4191842⟩,
  ⟨273,274,13,.progression 18,3487822688,4349096⟩,
  ⟨274,275,13,.progression 18,3197354964,3983179⟩,
  ⟨275,277,12,.progression 18,3196918178,3988305⟩,
  ⟨277,278,12,.progression 18,3180971235,3987685⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 52794314793 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,11,.progression 18,3164204291,3996503⟩,
  ⟨279,281,11,.progression 18,3481641996,4446136⟩,
  ⟨281,282,11,.progression 18,2890378193,3736481⟩,
  ⟨282,283,11,.progression 18,3397248962,4459913⟩,
  ⟨283,284,10,.progression 18,3150096198,4206267⟩,
  ⟨284,286,10,.progression 18,3211939078,4370664⟩,
  ⟨286,287,10,.progression 18,3529095313,4912590⟩,
  ⟨287,288,10,.progression 18,3014412361,4300570⟩,
  ⟨288,290,10,.progression 18,3394921640,4965788⟩,
  ⟨290,291,9,.progression 18,2681101488,4027930⟩,
  ⟨291,320,9,.progression 18,3572744865,5527849⟩,
  ⟨320,322,9,.progression 18,2966654843,4738430⟩,
  ⟨322,323,9,.progression 18,2983979777,4916319⟩,
  ⟨323,325,9,.progression 18,3532633774,6019813⟩,
  ⟨325,326,8,.progression 18,3432369487,6073075⟩,
  ⟨326,327,8,.progression 18,3220371867,5909176⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 51700401637 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,8,.progression 18,3021889631,5754333⟩,
  ⟨328,330,8,.progression 18,3062321971,6055818⟩,
  ⟨330,331,8,.progression 18,3089684231,6358373⟩,
  ⟨331,332,8,.progression 18,3005483061,6441529⟩,
  ⟨332,334,7,.progression 18,3420531764,7636793⟩,
  ⟨334,335,7,.progression 18,3176309587,7395087⟩,
  ⟨335,336,7,.progression 18,3082284233,7489836⟩,
  ⟨336,340,7,.progression 18,2989654281,7588847⟩,
  ⟨340,341,7,.progression 18,3401538662,9010854⟩,
  ⟨341,345,7,.progression 18,3254633580,9007572⟩,
  ⟨345,349,7,.progression 18,2922581572,8459287⟩,
  ⟨349,352,7,.progression 18,3163698571,9562943⟩,
  ⟨352,384,6,.progression 18,3202294132,10121663⟩,
  ⟨384,389,6,.progression 18,2923499110,9694520⟩,
  ⟨389,394,6,.progression 18,3215906992,11143639⟩,
  ⟨394,398,6,.progression 18,3255118641,11828544⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 50320979657 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,6,.progression 17,3261168883,12388895⟩,
  ⟨402,407,6,.progression 17,3203335799,12721610⟩,
  ⟨407,411,5,.progression 17,2960802793,12284975⟩,
  ⟨411,418,5,.progression 17,3160818656,13736008⟩,
  ⟨418,452,5,.progression 17,3002450467,13641540⟩,
  ⟨452,458,5,.geometry,3314109670,14785475⟩,
  ⟨458,463,5,.geometry,2991805765,12648665⟩,
  ⟨463,470,5,.geometry,3056892974,12253553⟩,
  ⟨470,475,5,.geometry,3435749863,13038212⟩,
  ⟨475,482,5,.geometry,3093975389,11121318⟩,
  ⟨482,516,5,.geometry,3149384514,10713725⟩,
  ⟨516,522,5,.geometry,3073119101,9905651⟩,
  ⟨522,528,4,.geometry,3098260288,9465907⟩,
  ⟨528,533,4,.geometry,3406387970,9858041⟩,
  ⟨533,540,4,.geometry,2991934553,8206659⟩,
  ⟨540,546,4,.geometry,3061099219,7960987⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 50446027125 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3204796710,7895722⟩,
  ⟨581,589,4,.geometry,3207350461,7484748⟩,
  ⟨589,596,4,.geometry,3137960159,6932666⟩,
  ⟨596,604,4,.geometry,3260074124,6817606⟩,
  ⟨604,611,4,.geometry,3211948311,6363001⟩,
  ⟨611,647,4,.geometry,3089043393,5785234⟩,
  ⟨647,654,3,.geometry,3152465814,5588580⟩,
  ⟨654,662,3,.geometry,3104156784,5219601⟩,
  ⟨662,674,3,.geometry,3298387329,5254369⟩,
  ⟨674,716,3,.geometry,3176764282,4793043⟩,
  ⟨716,728,3,.geometry,3257329774,4653419⟩,
  ⟨728,769,3,.geometry,3202130889,4333500⟩,
  ⟨769,782,3,.geometry,3161744028,4048678⟩,
  ⟨782,795,3,.geometry,3302948897,4003072⟩,
  ⟨795,837,3,.geometry,3207149032,3679091⟩,
  ⟨837,852,3,.geometry,3227431249,3501719⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 51288035285 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,2,.geometry,3234911861,3323498⟩,
  ⟨866,910,2,.geometry,3220262860,3136183⟩,
  ⟨910,924,2,.geometry,3208369154,2961431⟩,
  ⟨924,968,2,.geometry,3313972825,2899159⟩,
  ⟨968,981,2,.geometry,3251604989,2693941⟩,
  ⟨981,1024,2,.geometry,3300457591,2589079⟩,
  ⟨1024,1037,2,.geometry,3196703755,2375663⟩,
  ⟨1037,1051,1,.geometry,3359628336,2364147⟩,
  ⟨1051,1097,1,.geometry,3222864106,2148407⟩,
  ⟨1097,1155,1,.geometry,3205730981,2024019⟩,
  ⟨1155,1182,1,.geometry,3319780492,1983089⟩,
  ⟨1182,1238,1,.geometry,3294779086,1862790⟩,
  ⟨1238,1291,1,.geometry,3324292707,1779015⟩,
  ⟨1291,1345,1,.geometry,3274814012,1657382⟩,
  ⟨1345,1372,1,.geometry,3384236288,1619369⟩,
  ⟨1372,1377,1,.geometry,3318701189,1500132⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 52468027536 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3308666214,1414343⟩,
  ⟨1410,1415,0,.geometry,3400470937,1372279⟩,
  ⟨1415,1420,0,.geometry,3317423688,1268941⟩,
  ⟨1420,1425,0,.geometry,3408990534,1234961⟩,
  ⟨1425,1429,0,.geometry,3333972412,1143949⟩,
  ⟨1429,1433,0,.geometry,3330427339,1081704⟩,
  ⟨1433,1439,0,.geometry,3444501200,1058770⟩,
  ⟨1439,1443,0,.geometry,3460321318,1006453⟩,
  ⟨1443,1476,0,.geometry,3421761588,940987⟩,
  ⟨1476,1480,0,.geometry,3417745483,888770⟩,
  ⟨1480,1485,0,.geometry,3387028631,832326⟩,
  ⟨1485,1490,0,.geometry,3421262218,794989⟩,
  ⟨1490,1495,0,.geometry,3496725497,767149⟩,
  ⟨1495,1499,0,.geometry,3507994460,726768⟩,
  ⟨1499,1539,0,.geometry,3452321912,674978⟩,
  ⟨1539,1544,0,.geometry,3537988656,652961⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 54663462415 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,20,.geometry,3550687205,619107⟩,
  ⟨1549,1554,20,.geometry,3551228257,586424⟩,
  ⟨1554,1600,20,.geometry,3526155034,551077⟩,
  ⟨1600,1605,20,.geometry,3585526185,530445⟩,
  ⟨1605,1610,20,.geometry,3557006659,497997⟩,
  ⟨1610,1615,20,.geometry,3562477806,471607⟩,
  ⟨1615,1666,20,.geometry,3601679105,450881⟩,
  ⟨1666,1671,20,.geometry,3625761594,429059⟩,
  ⟨1671,1676,20,.geometry,3603830415,402941⟩,
  ⟨1676,1729,20,.geometry,3665083601,387150⟩,
  ⟨1729,1734,20,.geometry,3658388596,364915⟩,
  ⟨1734,1737,20,.geometry,2412384092,229259⟩,
  ⟨1737,1739,20,.off,1275016983,0⟩,
  ⟨1739,1795,20,.off,3695915683,0⟩,
  ⟨1795,1800,20,.off,3710796162,0⟩,
  ⟨1800,1856,20,.off,3740457517,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 54327915756 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3739727288,0⟩,
  ⟨1861,1920,20,.off,3824473866,0⟩,
  ⟨1920,1925,20,.off,3868513356,0⟩,
  ⟨1925,1985,20,.off,3825812363,0⟩,
  ⟨1985,1991,20,.off,3909391133,0⟩,
  ⟨1991,2051,20,.off,3917378192,0⟩,
  ⟨2051,2058,20,.off,3988609325,0⟩,
  ⟨2058,2122,20,.off,4046426845,0⟩,
  ⟨2122,2180,20,.off,4015550334,0⟩,
  ⟨2180,2184,20,.off,4116477624,0⟩,
  ⟨2184,2244,20,.off,4153494954,0⟩,
  ⟨2244,2306,19,.off,4196005036,0⟩,
  ⟨2306,2369,19,.off,4268038488,0⟩,
  ⟨2369,2433,19,.off,4257820619,0⟩,
  ⟨2433,2497,19,.off,4285778149,0⟩,
  ⟨2497,2561,19,.off,4315680756,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 64729178328 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4338273376,0⟩,
  ⟨2625,2689,19,.off,4397555848,0⟩,
  ⟨2689,2754,19,.off,4439346502,0⟩,
  ⟨2754,2819,19,.off,4480168131,0⟩,
  ⟨2819,2884,19,.off,4528220016,0⟩,
  ⟨2884,3009,19,.off,4539713541,0⟩,
  ⟨3009,3528,19,.off,2612679842,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 3079677 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 3079677 29335957256 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141600678117 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75316871244) (y := 66283806873) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 215039998380 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73439320263) (y := 141600678117) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 116113863482 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59473369177) (y := 56640494305) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 104494716430 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 52794314793) (y := 51700401637) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 220608579912 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 116113863482) (y := 104494716430) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 435648578292 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 215039998380) (y := 220608579912) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 100767006782 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 50320979657) (y := 50446027125) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 103756062821 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 51288035285) (y := 52468027536) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 204523069603 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 100767006782) (y := 103756062821) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 108991378171 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 54663462415) (y := 54327915756) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_3079677 (atoms : Atoms) : Ideal.Paid params 1023986 3079677 94065135584 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 3079677)
    (x := 64729178328) (y := 29335957256) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_3079677 (atoms : Atoms) : Ideal.Paid params 225653 3079677 203056513755 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 3079677)
    (x := 108991378171) (y := 94065135584) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_3079677 atoms)

private theorem M9948_3079677 (atoms : Atoms) : Ideal.Paid params 9948 3079677 407579583358 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 3079677)
    (x := 204523069603) (y := 203056513755) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_3079677 atoms)

private theorem M53_3079677 (atoms : Atoms) : Ideal.Paid params 53 3079677 843228161650 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 3079677)
    (x := 435648578292) (y := 407579583358) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_3079677 atoms)

private theorem budget : ticks 156134488364 ≤ params.sharpMainLo - ticks 843228161650 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 156134488364 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 843228161650) (amount := 156134488364)
    valid logRange (M53_3079677 atoms) budget

end Ideal.G614
