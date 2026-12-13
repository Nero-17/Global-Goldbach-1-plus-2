import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G667 and Blocks.VerifiedGroups.V667. -/
namespace Ideal.G667

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3174846400000000000,3212944556800000000,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,306887156322295977,102399553742599751,7856166568305159954772339⟩,
  ⟨1,5,594552522178001298,162199818067346325,7297762572028567703085089⟩,
  ⟨2,5,765243550833309275,183432271468042861,7162975400513528194057132⟩,
  ⟨2,6,1394502431447264897,288200318825751957,6740562032640502589871304⟩,
  ⟨2,7,2248989554324755868,422851700518776826,6401187190075849540354484⟩,
  ⟨2,8,3366335712426744841,589883184477938731,6149774105545361884716298⟩,
  ⟨2,9,4784545389357356774,791122679702132506,5969114908474125604005010⟩,
  ⟨2,10,6478919199953990873,1024839704589396893,5812878071584869928211055⟩,
  ⟨2,11,8499647141380904269,1293322137728538385,5692308362618707306170470⟩,
  ⟨2,12,10839002212656839307,1595938068135370474,5591016365880323777174727⟩,
  ⟨2,13,13485753130101838465,1932140187907549012,5500737004413336175994692⟩,
  ⟨2,14,16466201909811484226,2302857171627930467,5423689941208940910947665⟩,
  ⟨3,13,22563294233482196945,2816479330129412040,5316884007411288701377692⟩,
  ⟨3,14,27805789372004505770,3395779001461785881,5221283593880831063806112⟩,
  ⟨3,15,33701276015997180618,4033735181151350636,5140336442780056413265759⟩,
  ⟨4,15,60449424513370544282,6291253392563268935,5068122547727050368571483⟩,
  ⟨5,15,107396173499369094174,9821128350458395369,5032922796059526436203919⟩,
  ⟨6,15,189538200041942670411,15328944512785144195,5016754314523528495177553⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8674672893,156845702⟩,
  ⟨35,66,17,.progression 14,8388732460,147220913⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7628191255,123060441⟩,
  ⟨70,72,17,.progression 14,7192186743,110211842⟩,
  ⟨72,75,17,.progression 14,6994499214,104662978⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6458360570,90333419⟩,
  ⟨79,80,17,.progression 14,6145481774,82507852⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5726616085,72478387⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 12,5251681360,61917382⟩,
  ⟨84,85,17,.progression 11,9988983221,112916659⟩,
  ⟨85,86,17,.progression 11,9432518520,101551849⟩,
  ⟨86,87,17,.progression 10,4506810550,46672064⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87599114133 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7894221074,73052098⟩,
  ⟨90,91,17,.progression 9,3716046608,32676119⟩,
  ⟨91,92,17,.progression 8,3661794321,31797161⟩,
  ⟨92,93,16,.progression 8,6788420682,55256827⟩,
  ⟨93,94,16,.progression 8,3242586873,25409934⟩,
  ⟨94,95,16,.progression 7,3123413404,23722595⟩,
  ⟨95,96,16,.progression 7,5990148583,43911725⟩,
  ⟨96,97,16,.progression 7,5656083913,39522070⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10445142442,68437948⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2413022448,14801571⟩,
  ⟨129,130,16,.progression 5,6751863779,39149799⟩,
  ⟨130,131,16,.progression 5,6430600428,35781915⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66596864317 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2029910619,10796431⟩,
  ⟨132,133,16,.progression 5,3920532790,20272248⟩,
  ⟨133,134,16,.progression 5,5616056719,27994923⟩,
  ⟨134,135,16,.progression 5,3615874244,17539149⟩,
  ⟨135,136,16,.progression 4,1740137478,8189362⟩,
  ⟨136,137,16,.progression 4,6541855000,29266107⟩,
  ⟨137,138,16,.progression 4,1542260451,6583360⟩,
  ⟨138,139,16,.progression 4,4449177173,18421597⟩,
  ⟨139,140,16,.progression 4,4261227382,17073582⟩,
  ⟨140,141,16,.progression 3,4053131696,15629962⟩,
  ⟨141,142,16,.progression 3,3877431314,14420420⟩,
  ⟨142,143,16,.progression 3,3687186163,13172831⟩,
  ⟨143,144,16,.progression 3,4691873683,16163546⟩,
  ⟨144,145,16,.progression 3,5576269792,18491188⟩,
  ⟨145,146,16,.progression 2,3167038040,10050728⟩,
  ⟨146,147,16,.progression 2,3055808435,9414600⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62079251013 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 2,2914687263,8643837⟩,
  ⟨148,149,15,.progression 1,2772720634,7907977⟩,
  ⟨149,150,15,.progression 1,4433598703,12233051⟩,
  ⟨150,151,15,.progression 1,5061729246,13434759⟩,
  ⟨151,152,15,.progression 1,3999800543,10198828⟩,
  ⟨152,153,15,.progression 1,3837094719,9490969⟩,
  ⟨153,154,15,.progression 1,2921854669,6979380⟩,
  ⟨154,155,15,.progression 0,4169063747,9590907⟩,
  ⟨155,156,15,.progression 0,2669890803,5947833⟩,
  ⟨156,157,15,.progression 0,4423336937,9443593⟩,
  ⟨157,158,15,.progression 0,3023128295,6242879⟩,
  ⟨158,159,15,.progression 0,3480317616,6971485⟩,
  ⟨159,160,15,.progression 0,3310297558,6400165⟩,
  ⟨160,161,15,.progression 0,3680034560,6885835⟩,
  ⟨161,162,15,.progression 21,4506516962,8164826⟩,
  ⟨162,163,15,.progression 21,3812214588,6637789⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59151460956 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2735634838,4601468⟩,
  ⟨192,193,15,.progression 21,3472435712,5626627⟩,
  ⟨193,194,15,.progression 21,3318036131,5199618⟩,
  ⟨194,195,15,.progression 21,3591535868,5475218⟩,
  ⟨195,196,15,.progression 21,2267242883,3330128⟩,
  ⟨196,197,15,.progression 21,5030979174,7152237⟩,
  ⟨197,198,15,.progression 21,3082750251,4255020⟩,
  ⟨198,199,15,.progression 21,4255562879,5721222⟩,
  ⟨199,200,14,.progression 21,3109166540,4066271⟩,
  ⟨200,201,14,.progression 21,2976253339,3811751⟩,
  ⟨201,202,14,.progression 21,3118440815,3909520⟩,
  ⟨202,256,14,.progression 21,2977992069,3666158⟩,
  ⟨256,257,14,.progression 20,3874527665,4634613⟩,
  ⟨257,258,14,.progression 20,2720842636,3168251⟩,
  ⟨258,260,14,.progression 20,3524477042,3982530⟩,
  ⟨260,261,14,.progression 20,3808844006,4193347⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53937515827 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2780222081,2989394⟩,
  ⟨262,264,14,.progression 20,2852585370,2998727⟩,
  ⟨264,265,14,.progression 20,4479694129,4620109⟩,
  ⟨265,266,14,.progression 20,2781025334,2815297⟩,
  ⟨266,267,14,.progression 20,3184731843,3174691⟩,
  ⟨267,269,14,.progression 20,2530101222,2488602⟩,
  ⟨269,270,14,.progression 20,3392474984,3303749⟩,
  ⟨270,271,14,.progression 20,3382934891,3265418⟩,
  ⟨271,273,14,.progression 20,3239246429,3109541⟩,
  ⟨273,274,14,.progression 20,3366334097,3220000⟩,
  ⟨274,275,14,.progression 19,3079987709,2894137⟩,
  ⟨275,277,14,.progression 19,3073563729,2841816⟩,
  ⟨277,278,14,.progression 19,3054343793,2782658⟩,
  ⟨278,279,14,.progression 19,3035632358,2732787⟩,
  ⟨279,281,14,.progression 19,3338859223,2975558⟩,
  ⟨281,282,14,.progression 19,2770805976,2452435⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50391208087 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3255336580,2867232⟩,
  ⟨283,284,14,.progression 19,3018091067,2652301⟩,
  ⟨284,286,14,.progression 19,3078088730,2705160⟩,
  ⟨286,287,14,.progression 19,3382962179,2980815⟩,
  ⟨287,288,14,.progression 19,2890418134,2560003⟩,
  ⟨288,290,14,.progression 19,3256191544,2904808⟩,
  ⟨290,291,13,.progression 19,2571499269,2316845⟩,
  ⟨291,320,13,.progression 19,3427847251,3127575⟩,
  ⟨320,322,13,.progression 19,2847366765,2637889⟩,
  ⟨322,323,13,.progression 19,2865003126,2697806⟩,
  ⟨323,325,13,.progression 19,3393081771,3256491⟩,
  ⟨325,326,12,.progression 19,3299524515,3238937⟩,
  ⟨326,327,12,.progression 19,3097075220,3112461⟩,
  ⟨327,328,11,.progression 19,2905656087,2995910⟩,
  ⟨328,330,11,.progression 19,2943047691,3118915⟩,
  ⟨330,331,11,.progression 19,2967724401,3240729⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49245328207 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2885197641,3251399⟩,
  ⟨332,334,10,.progression 19,3282977001,3821262⟩,
  ⟨334,335,10,.progression 19,3047762324,3670278⟩,
  ⟨335,336,10,.progression 19,2956708868,3689189⟩,
  ⟨336,340,10,.progression 19,2866998626,3711661⟩,
  ⟨340,341,10,.progression 19,3260999744,4379489⟩,
  ⟨341,345,9,.progression 19,3117669305,4352161⟩,
  ⟨345,349,9,.progression 19,2796314379,4064846⟩,
  ⟨349,352,9,.progression 19,3023451439,4572955⟩,
  ⟨352,384,9,.progression 19,3059843136,4818648⟩,
  ⟨384,389,8,.progression 19,2793007353,4595373⟩,
  ⟨389,394,8,.progression 19,3069810766,5263250⟩,
  ⟨394,398,8,.progression 19,3104331440,5566935⟩,
  ⟨398,402,8,.progression 19,3107161384,5821331⟩,
  ⟨402,407,8,.progression 19,3048995208,5974396⟩,
  ⟨407,411,8,.progression 19,2819034030,5766535⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48313582352 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3009962846,6444573⟩,
  ⟨418,452,7,.progression 19,2857496869,6397522⟩,
  ⟨452,458,7,.progression 19,3152122038,7394264⟩,
  ⟨458,463,7,.progression 19,2843711797,6987888⟩,
  ⟨463,470,7,.progression 19,2903621773,7470068⟩,
  ⟨470,475,7,.progression 18,3261135347,8786587⟩,
  ⟨475,482,7,.progression 18,2934557218,8263099⟩,
  ⟨482,516,7,.progression 18,2984780331,8789366⟩,
  ⟨516,522,6,.progression 18,2909346244,8952965⟩,
  ⟨522,528,6,.progression 18,2929758425,9434435⟩,
  ⟨528,533,6,.geometry,3220223722,10439834⟩,
  ⟨533,540,6,.geometry,2827602888,8690992⟩,
  ⟨540,546,6,.geometry,2892104275,8430822⟩,
  ⟨546,581,6,.geometry,3026912787,8361705⟩,
  ⟨581,589,5,.geometry,3027095711,7926477⟩,
  ⟨589,596,5,.geometry,2956279935,7341812⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47866824615 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3065576398,7219962⟩,
  ⟨604,611,5,.geometry,3014546153,6738527⟩,
  ⟨611,647,5,.geometry,2893234199,6126662⟩,
  ⟨647,654,5,.geometry,2947384236,5918402⟩,
  ⟨654,662,5,.geometry,2902866920,5527647⟩,
  ⟨662,674,5,.geometry,3085232345,5564467⟩,
  ⟨674,716,5,.geometry,2972199938,5075915⟩,
  ⟨716,728,5,.geometry,3048356375,4928051⟩,
  ⟨728,769,5,.geometry,2997482828,4589251⟩,
  ⟨769,782,4,.geometry,2955665785,4287620⟩,
  ⟨782,795,4,.geometry,3082509689,4239322⟩,
  ⟨795,837,4,.geometry,2987930713,3896221⟩,
  ⟨837,852,4,.geometry,3001374080,3708380⟩,
  ⟨852,866,4,.geometry,3008116061,3519642⟩,
  ⟨866,910,4,.geometry,2997343560,3321272⟩,
  ⟨910,924,4,.geometry,2989227858,3136206⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 48026844685 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3090783164,3070259⟩,
  ⟨968,981,4,.geometry,3035880459,2852930⟩,
  ⟨981,1024,4,.geometry,3084936965,2741879⟩,
  ⟨1024,1037,3,.geometry,2987976533,2515868⟩,
  ⟨1037,1051,3,.geometry,3138851379,2503672⟩,
  ⟨1051,1097,3,.geometry,3009867632,2275200⟩,
  ⟨1097,1155,3,.geometry,2992615643,2143471⟩,
  ⟨1155,1182,3,.geometry,3097711258,2100125⟩,
  ⟨1182,1238,3,.geometry,3072978925,1972726⟩,
  ⟨1238,1291,3,.geometry,3099040652,1884008⟩,
  ⟨1291,1345,3,.geometry,3051395591,1755196⟩,
  ⟨1345,1372,3,.geometry,3151720909,1714940⟩,
  ⟨1372,1377,2,.geometry,3088991361,1588665⟩,
  ⟨1377,1410,2,.geometry,3069376443,1497813⟩,
  ⟨1410,1415,2,.geometry,3143788099,1453267⟩,
  ⟨1415,1420,2,.geometry,3066136568,1343831⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49215465431 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3149819853,1307845⟩,
  ⟨1425,1429,2,.geometry,3079542570,1211462⟩,
  ⟨1429,1433,2,.geometry,3075258211,1145543⟩,
  ⟨1433,1439,1,.geometry,3179022443,1121255⟩,
  ⟨1439,1443,1,.geometry,3189704108,1065851⟩,
  ⟨1443,1476,1,.geometry,3150095390,996522⟩,
  ⟨1476,1480,1,.geometry,3142214017,941222⟩,
  ⟨1480,1485,1,.geometry,3109642150,881447⟩,
  ⟨1485,1490,1,.geometry,3136611333,841907⟩,
  ⟨1490,1495,1,.geometry,3200971487,812423⟩,
  ⟨1495,1499,1,.geometry,3206319361,769659⟩,
  ⟨1499,1539,1,.geometry,3150349866,714813⟩,
  ⟨1539,1544,1,.geometry,3223193186,691496⟩,
  ⟨1544,1549,1,.geometry,3235106279,655644⟩,
  ⟨1549,1554,0,.geometry,3239981635,621032⟩,
  ⟨1554,1600,0,.geometry,3215025588,583599⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50697219197 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3266974709,561750⟩,
  ⟨1605,1610,0,.geometry,3238734378,527387⟩,
  ⟨1610,1615,0,.geometry,3241343196,499440⟩,
  ⟨1615,1666,0,.geometry,3274534392,477491⟩,
  ⟨1666,1671,0,.geometry,3293835939,454380⟩,
  ⟨1671,1676,0,.geometry,3271229545,426721⟩,
  ⟨1676,1729,0,.geometry,3324010711,409998⟩,
  ⟨1729,1734,0,.geometry,3315014505,386450⟩,
  ⟨1734,1739,0,.geometry,3338990932,367723⟩,
  ⟨1739,1795,0,.geometry,3342786570,347721⟩,
  ⟨1795,1800,0,.geometry,3352949241,329270⟩,
  ⟨1800,1856,0,.geometry,3376307092,312856⟩,
  ⟨1856,1861,0,.geometry,3372121533,294863⟩,
  ⟨1861,1920,21,.geometry,3433226104,284068⟩,
  ⟨1920,1925,21,.geometry,3453234095,270483⟩,
  ⟨1925,1985,21,.geometry,3395413599,251812⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 53296908954 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3448831697,242063⟩,
  ⟨1991,2051,21,.geometry,3434460866,228030⟩,
  ⟨2051,2058,21,.geometry,3474584884,218185⟩,
  ⟨2058,2115,21,.geometry,1691061244,101787⟩,
  ⟨2115,2122,21,.off,1809745742,0⟩,
  ⟨2122,2180,21,.off,3451440412,0⟩,
  ⟨2180,2184,21,.off,3513464946,0⟩,
  ⟨2184,2244,21,.off,3519586822,0⟩,
  ⟨2244,2306,21,.off,3532609657,0⟩,
  ⟨2306,2369,21,.off,3591698995,0⟩,
  ⟨2369,2433,21,.off,3581486525,0⟩,
  ⟨2433,2497,21,.off,3603326943,0⟩,
  ⟨2497,2561,21,.off,3626720987,0⟩,
  ⟨2561,2625,21,.off,3643892549,0⟩,
  ⟨2625,2689,21,.off,3691778514,0⟩,
  ⟨2689,2754,21,.off,3724875467,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 53340356315 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3757066496,0⟩,
  ⟨2819,2884,21,.off,3795213130,0⟩,
  ⟨2884,3009,21,.off,3802635668,0⟩,
  ⟨3009,3076,21,.off,3859853569,0⟩,
  ⟨3076,3203,21,.off,3925276737,0⟩,
  ⟨3203,3328,21,.off,3950944757,0⟩,
  ⟨3328,3396,21,.off,3979291479,0⟩,
  ⟨3396,3530,21,.off,4053988804,0⟩,
  ⟨3530,3531,20,.off,4070040666,0⟩,
  ⟨3531,3532,20,.off,4127898920,0⟩,
  ⟨3532,3534,20,.off,4123839044,0⟩,
  ⟨3534,3535,20,.off,4180473950,0⟩,
  ⟨3535,3536,20,.off,4200453131,0⟩,
  ⟨3536,3538,20,.off,4254116402,0⟩,
  ⟨3538,3539,20,.off,4280153374,0⟩,
  ⟨3539,3541,20,.off,4295495056,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 64656741183 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4363313745,0⟩,
  ⟨3542,3543,20,.off,4386905225,0⟩,
  ⟨3543,3544,20,.off,1290683970,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 10040902940 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154195978450 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87599114133) (y := 66596864317) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121230711969 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62079251013) (y := 59151460956) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275426690419 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154195978450) (y := 121230711969) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104328723914 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53937515827) (y := 50391208087) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 97558910559 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 49245328207) (y := 48313582352) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 201887634473 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104328723914) (y := 97558910559) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 477314324892 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275426690419) (y := 201887634473) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95893669300 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47866824615) (y := 48026844685) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 99912684628 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 49215465431) (y := 50697219197) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 195806353928 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95893669300) (y := 99912684628) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 106637265269 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 53296908954) (y := 53340356315) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 74697644123 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 64656741183) (y := 10040902940) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 181334909392 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 106637265269) (y := 74697644123) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 377141263320 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 195806353928) (y := 181334909392) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 854455588212 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 477314324892) (y := 377141263320) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 144918823396 ≤ params.sharpMainLo - ticks 854455588212 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 144918823396 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 854455588212) (amount := 144918823396)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G667
