import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G649 and Blocks.VerifiedGroups.V649. -/
namespace Ideal.G649

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2150400000000000000,2202009600000000000,59,5632742⟩
def heads : Array DesignQuote := #[
  ⟨1,4,372889754468602975,124422750521480040,7856166570379437283267864⟩,
  ⟨1,5,722423664029409763,197084330550428356,7297762573955408652839511⟩,
  ⟨2,5,929825421031533340,222883273571942590,7162975402404781052391287⟩,
  ⟨2,6,1694419781620656895,350183912515917492,6740562034420224911700874⟩,
  ⟨2,7,2732682499686899740,513794930918178646,6401187191765966132000883⟩,
  ⟨2,8,4090337669337062958,716750079630292203,6149774107169097442203792⟩,
  ⟨2,9,5813563445437883618,961270398266524024,5969114910050161399348851⟩,
  ⟨2,10,7872348316436551049,1245253228438498108,5812878073119654239664178⟩,
  ⟨2,11,10327676704064178992,1571478505570484585,5692308364121657387578014⟩,
  ⟨2,12,13170159752371161235,1939178412813057949,5591016367356529556438765⟩,
  ⟨2,13,16386150652352657075,2347687932086520544,5500737005865705338367544⟩,
  ⟨2,14,20007608227412849344,2798135469147686915,5423689942640967203163359⟩,
  ⟨3,13,27416009656439253567,3422222971034406052,5316884008815114837054055⟩,
  ⟨3,14,33786014680844792744,4126113328452807366,5221283595259415655956520⟩,
  ⟨3,15,40949450901722261554,4901275520943197979,5140336444137268388265706⟩,
  ⟨4,15,73450356504753068870,7644320924463837463,5068122549065195583210834⟩,
  ⟨5,15,130494000336147091126,11933370390071935467,5032922797388377799164108⟩,
  ⟨6,15,230302413140536225647,18625759284714769983,5016754315848110865825177⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8680070428,158271906⟩,
  ⟨35,66,17,.progression 14,8394141945,148653154⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7633633198,124509363⟩,
  ⟨70,72,17,.progression 14,7197648450,111671004⟩,
  ⟨72,75,17,.progression 14,6999970746,106127126⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 13,6463859284,91736401⟩,
  ⟨79,80,17,.progression 13,6150997479,83787893⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 12,5732156087,73683657⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 11,5257250763,62792086⟩,
  ⟨84,85,17,.progression 10,10000156311,114480230⟩,
  ⟨85,86,17,.progression 10,9443730266,102954256⟩,
  ⟨86,87,17,.progression 10,4512431834,47353272⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87692067139 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,16,.progression 8,7904409495,74130681⟩,
  ⟨90,91,16,.progression 8,3720374950,33145012⟩,
  ⟨91,92,16,.progression 8,3665942338,32253521⟩,
  ⟨92,93,16,.progression 7,6795142910,56115019⟩,
  ⟨93,94,16,.progression 7,3245957873,25791342⟩,
  ⟨94,95,16,.progression 7,3126792554,24085800⟩,
  ⟨95,96,16,.progression 7,5996925153,44641896⟩,
  ⟨96,97,16,.progression 6,5662885108,40227693⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10458814215,69565494⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2416457508,15060653⟩,
  ⟨129,130,16,.progression 5,6762213915,39778823⟩,
  ⟨130,131,16,.progression 5,6440982088,36414693⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66688108734 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2033382907,11008756⟩,
  ⟨132,133,16,.progression 5,3927492563,20698701⟩,
  ⟨133,134,16,.progression 4,5626526261,28571522⟩,
  ⟨134,135,16,.progression 4,3622869030,17876175⟩,
  ⟨135,136,16,.progression 4,1743643135,8340878⟩,
  ⟨136,137,16,.progression 4,6555931171,29876760⟩,
  ⟨137,138,16,.progression 4,1545792132,6737105⟩,
  ⟨138,139,16,.progression 3,4459797645,18863323⟩,
  ⟨139,140,16,.progression 3,4271875877,17441335⟩,
  ⟨140,141,16,.progression 3,4063812639,15940403⟩,
  ⟨141,142,16,.progression 3,3888141034,14732539⟩,
  ⟨142,143,16,.progression 3,3697928507,13486854⟩,
  ⟨143,144,15,.progression 2,4705361684,16550632⟩,
  ⟨144,145,15,.progression 2,5591053537,18863395⟩,
  ⟨145,146,15,.progression 2,3174620489,10246370⟩,
  ⟨146,147,15,.progression 2,3062588124,9611108⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62229662591 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2921127840,8827660⟩,
  ⟨148,149,15,.progression 1,2779181874,8078507⟩,
  ⟨149,150,15,.progression 1,4444396046,12518735⟩,
  ⟨150,151,15,.progression 1,5074727285,13779698⟩,
  ⟨151,152,15,.progression 1,4010668900,10488160⟩,
  ⟨152,153,15,.progression 0,3847991777,9757217⟩,
  ⟨153,154,15,.progression 0,2930599593,7143428⟩,
  ⟨154,155,15,.progression 0,4182222594,9805052⟩,
  ⟨155,156,15,.progression 0,2678685613,6091318⟩,
  ⟨156,157,15,.progression 0,4438780865,9696411⟩,
  ⟨157,158,15,.progression 0,3034190251,6424456⟩,
  ⟨158,159,15,.progression 0,3493626482,7190497⟩,
  ⟨159,160,15,.progression 0,3323648093,6620529⟩,
  ⟨160,161,15,.progression 21,3695657099,7084400⟩,
  ⟨161,162,15,.progression 21,4526663974,8351688⟩,
  ⟨162,163,15,.progression 21,3830178151,6804945⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59351009138 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2749144403,4727542⟩,
  ⟨192,193,15,.progression 21,3490503303,5795778⟩,
  ⟨193,194,15,.progression 21,3336154501,5369742⟩,
  ⟨194,195,15,.progression 21,3611967509,5667537⟩,
  ⟨195,196,15,.progression 21,2280909763,3459219⟩,
  ⟨196,197,14,.progression 21,5059081938,7455340⟩,
  ⟨197,198,14,.progression 21,3098592148,4451034⟩,
  ⟨198,199,14,.progression 21,4275543837,6005941⟩,
  ⟨199,200,14,.progression 21,3122858857,4286670⟩,
  ⟨200,201,14,.progression 21,2989984562,4033314⟩,
  ⟨201,202,14,.progression 20,3133592824,4107425⟩,
  ⟨202,256,14,.progression 20,2993189306,3812427⟩,
  ⟨256,257,14,.progression 20,3895314091,4826036⟩,
  ⟨257,258,14,.progression 20,2736128630,3309393⟩,
  ⟨258,260,14,.progression 20,3545390550,4176236⟩,
  ⟨260,261,14,.progression 20,3832618496,4414183⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54226872535 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2798456895,3159244⟩,
  ⟨262,264,14,.progression 20,2872283815,3182738⟩,
  ⟨264,265,14,.progression 20,4512149327,4924092⟩,
  ⟨265,266,14,.progression 20,2802258488,3014746⟩,
  ⟨266,267,14,.progression 20,3210287754,3415397⟩,
  ⟨267,269,14,.progression 20,2551462748,2690357⟩,
  ⟨269,270,14,.progression 20,3422463446,3587686⟩,
  ⟨270,271,14,.progression 20,3414450109,3564651⟩,
  ⟨271,273,14,.progression 19,3270848726,3362157⟩,
  ⟨273,274,14,.progression 19,3400915781,3433516⟩,
  ⟨274,275,14,.progression 19,3113226173,3096548⟩,
  ⟨275,277,14,.progression 19,3108345804,3054207⟩,
  ⟨277,278,14,.progression 19,3090683617,3005198⟩,
  ⟨278,279,14,.progression 19,3073534795,2965535⟩,
  ⟨279,281,14,.progression 19,3382725991,3245711⟩,
  ⟨281,282,14,.progression 19,2808928805,2687826⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50885411883 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3302395823,3158607⟩,
  ⟨283,284,14,.progression 19,3063807273,2936099⟩,
  ⟨284,286,13,.progression 19,3125916627,3008861⟩,
  ⟨286,287,13,.progression 19,3435499022,3332537⟩,
  ⟨287,288,13,.progression 19,2935281103,2876484⟩,
  ⟨288,290,13,.progression 19,3306704641,3279118⟩,
  ⟨290,291,13,.progression 19,2612652086,2627285⟩,
  ⟨291,320,12,.progression 19,3485006673,3562638⟩,
  ⟨320,322,12,.progression 19,2894621486,3018286⟩,
  ⟨322,323,11,.progression 19,2911121374,3099267⟩,
  ⟨323,325,11,.progression 19,3444022347,3756188⟩,
  ⟨325,326,11,.progression 19,3346231632,3751096⟩,
  ⟨326,327,11,.progression 19,3140065997,3617573⟩,
  ⟨327,328,10,.progression 19,2945901970,3493855⟩,
  ⟨328,330,10,.progression 19,2983767238,3648837⟩,
  ⟨330,331,10,.progression 19,3008737449,3803025⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49994702497 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2925021729,3826549⟩,
  ⟨332,334,10,.progression 19,3330011776,4508936⟩,
  ⟨334,335,9,.progression 19,3092619608,4341397⟩,
  ⟨335,336,9,.progression 19,2999986496,4373782⟩,
  ⟨336,340,9,.progression 19,2908718320,4409864⟩,
  ⟨340,341,9,.progression 19,3308171207,5213320⟩,
  ⟨341,345,9,.progression 19,3163994988,5190151⟩,
  ⟨345,349,8,.progression 19,2837532219,4855714⟩,
  ⟨349,352,8,.progression 19,3067535778,5470857⟩,
  ⟨352,384,8,.progression 19,3103948825,5772737⟩,
  ⟨384,389,8,.progression 19,2833238805,5512654⟩,
  ⟨389,394,8,.progression 19,3116116699,6320945⟩,
  ⟨394,398,7,.progression 19,3153403253,6693071⟩,
  ⟨398,402,7,.progression 19,3155472490,7005761⟩,
  ⟨402,407,7,.progression 19,3095562520,7196475⟩,
  ⟨407,411,7,.progression 19,2861317545,6951555⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 49040296026 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3054998890,7774769⟩,
  ⟨418,452,7,.progression 19,2902298452,7723066⟩,
  ⟨452,458,7,.progression 19,3203998941,8931871⟩,
  ⟨458,463,7,.progression 18,2892810987,8438936⟩,
  ⟨463,470,7,.progression 18,2956171171,9005151⟩,
  ⟨470,475,6,.progression 18,3318764324,10583409⟩,
  ⟨475,482,6,.progression 18,2985125290,9960995⟩,
  ⟨482,516,6,.progression 18,3034831194,10603352⟩,
  ⟨516,522,6,.geometry,2957626761,10397247⟩,
  ⟨522,528,6,.geometry,2980728140,9935679⟩,
  ⟨528,533,5,.geometry,3278655931,10347274⟩,
  ⟨533,540,5,.geometry,2877266305,8613937⟩,
  ⟨540,546,5,.geometry,2941166077,8356074⟩,
  ⟨546,581,5,.geometry,3076347403,8287569⟩,
  ⟨581,589,5,.geometry,3075794742,7856200⟩,
  ⟨589,596,5,.geometry,3006175790,7276719⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 48686852646 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3119842261,7155949⟩,
  ⟨604,611,5,.geometry,3070450667,6678783⟩,
  ⟨611,647,5,.geometry,2949516873,6072342⟩,
  ⟨647,654,5,.geometry,3007450610,5865929⟩,
  ⟨654,662,5,.geometry,2964814438,5478639⟩,
  ⟨662,674,4,.geometry,3150454701,5515132⟩,
  ⟨674,716,4,.geometry,3032263788,5030911⟩,
  ⟨716,728,4,.geometry,3107001162,4884358⟩,
  ⟨728,769,4,.geometry,3052163864,4548562⟩,
  ⟨769,782,4,.geometry,3011384388,4249605⟩,
  ⟨782,795,4,.geometry,3143415646,4201735⟩,
  ⟨795,837,4,.geometry,3049776314,3861677⟩,
  ⟨837,852,4,.geometry,3066462447,3675501⟩,
  ⟨852,866,4,.geometry,3076466182,3488436⟩,
  ⟨866,910,4,.geometry,3068664040,3291825⟩,
  ⟨910,924,3,.geometry,3061754609,3108400⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 49008989774 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3161677454,3043038⟩,
  ⟨968,981,3,.geometry,3101291031,2827635⟩,
  ⟨981,1024,3,.geometry,3146948866,2717570⟩,
  ⟨1024,1037,3,.geometry,3047088521,2493562⟩,
  ⟨1037,1051,3,.geometry,3203951948,2481474⟩,
  ⟨1051,1097,3,.geometry,3075261385,2255028⟩,
  ⟨1097,1155,3,.geometry,3060704831,2124467⟩,
  ⟨1155,1182,3,.geometry,3171550715,2081506⟩,
  ⟨1182,1238,3,.geometry,3149657235,1955236⟩,
  ⟨1238,1291,2,.geometry,3173011092,1867304⟩,
  ⟨1291,1345,2,.geometry,3118770775,1739635⟩,
  ⟨1345,1372,2,.geometry,3215462039,1699735⟩,
  ⟨1372,1377,2,.geometry,3145471760,1574580⟩,
  ⟨1377,1410,2,.geometry,3128172765,1484534⟩,
  ⟨1410,1415,2,.geometry,3206944382,1440383⟩,
  ⟨1415,1420,2,.geometry,3130657479,1331916⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 50269739881 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,1,.geometry,3216510287,1296250⟩,
  ⟨1425,1429,1,.geometry,3145118586,1200721⟩,
  ⟨1429,1433,1,.geometry,3141135120,1135386⟩,
  ⟨1433,1439,1,.geometry,3248036101,1111314⟩,
  ⟨1439,1443,1,.geometry,3262233574,1056401⟩,
  ⟨1443,1476,1,.geometry,3225132112,987686⟩,
  ⟨1476,1480,1,.geometry,3220573534,932877⟩,
  ⟨1480,1485,1,.geometry,3190826096,873632⟩,
  ⟨1485,1490,1,.geometry,3222247711,834442⟩,
  ⟨1490,1495,1,.geometry,3292422360,805220⟩,
  ⟨1495,1499,0,.geometry,3300134138,762835⟩,
  ⟨1499,1539,0,.geometry,3235791564,708475⟩,
  ⟨1539,1544,0,.geometry,3303544479,685365⟩,
  ⟨1544,1549,0,.geometry,3308332397,649832⟩,
  ⟨1549,1554,0,.geometry,3309990972,615526⟩,
  ⟨1554,1600,0,.geometry,3287820326,578425⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 51924083744 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3344432164,556770⟩,
  ⟨1605,1610,0,.geometry,3319119513,522711⟩,
  ⟨1610,1615,0,.geometry,3325575976,495012⟩,
  ⟨1615,1666,0,.geometry,3363574818,473257⟩,
  ⟨1666,1671,0,.geometry,3387530014,450351⟩,
  ⟨1671,1676,0,.geometry,3368548858,422937⟩,
  ⟨1676,1729,0,.geometry,3427381974,406363⟩,
  ⟨1729,1734,0,.geometry,3422752311,383024⟩,
  ⟨1734,1739,0,.geometry,3452367620,364463⟩,
  ⟨1739,1795,21,.geometry,3452946420,344638⟩,
  ⟨1795,1800,21,.geometry,3453190207,326351⟩,
  ⟨1800,1856,21,.geometry,3466543345,310082⟩,
  ⟨1856,1861,21,.geometry,3451292181,292248⟩,
  ⟨1861,1920,21,.geometry,3514082913,281549⟩,
  ⟨1920,1925,21,.geometry,3538408300,268085⟩,
  ⟨1925,1985,21,.geometry,3483064687,249580⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 54776958722 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1990,21,.geometry,3210351726,217993⟩,
  ⟨1990,1991,21,.off,331344187,0⟩,
  ⟨1991,2051,21,.off,3531531305,0⟩,
  ⟨2051,2058,21,.off,3577292266,0⟩,
  ⟨2058,2122,21,.off,3609927581,0⟩,
  ⟨2122,2180,21,.off,3562925436,0⟩,
  ⟨2180,2184,21,.off,3632039846,0⟩,
  ⟨2184,2244,21,.off,3643645615,0⟩,
  ⟨2244,2306,21,.off,3662611698,0⟩,
  ⟨2306,2369,21,.off,3729633582,0⟩,
  ⟨2369,2433,21,.off,3724983885,0⟩,
  ⟨2433,2497,21,.off,3753865265,0⟩,
  ⟨2497,2561,21,.off,3784642950,0⟩,
  ⟨2561,2625,21,.off,3809194932,0⟩,
  ⟨2625,2689,21,.off,3866205938,0⟩,
  ⟨2689,2754,21,.off,3908084135,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 55338498340 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3949322346,0⟩,
  ⟨2819,2884,21,.off,3997182967,0⟩,
  ⟨2884,3009,21,.off,4012957609,0⟩,
  ⟨3009,3076,21,.off,4081628065,0⟩,
  ⟨3076,3203,20,.off,4152350778,0⟩,
  ⟨3203,3328,20,.off,4158395688,0⟩,
  ⟨3328,3396,20,.off,4166465883,0⟩,
  ⟨3396,3530,20,.off,4222201001,0⟩,
  ⟨3530,3531,20,.off,4229448304,0⟩,
  ⟨3531,3532,20,.off,4296532467,0⟩,
  ⟨3532,3534,20,.off,4299500593,0⟩,
  ⟨3534,3535,20,.off,4366035084,0⟩,
  ⟨3535,3536,20,.off,4394684886,0⟩,
  ⟨3536,3538,20,.off,4458923487,0⟩,
  ⟨3538,3539,20,.off,4494626541,0⟩,
  ⟨3539,3540,20,.off,4264745829,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5632742 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5632742 67545001528 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 128917771325 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66688108734) (y := 62229662591) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216609838464 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87692067139) (y := 128917771325) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113577881673 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59351009138) (y := 54226872535) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 100880114380 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 50885411883) (y := 49994702497) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 214457996053 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113577881673) (y := 100880114380) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 431067834517 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216609838464) (y := 214457996053) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 97727148672 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 49040296026) (y := 48686852646) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 99278729655 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 49008989774) (y := 50269739881) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 197005878327 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 97727148672) (y := 99278729655) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1244660 (atoms : Atoms) : Ideal.Paid params 261220 1244660 106701042466 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1244660)
    (x := 51924083744) (y := 54776958722) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1244660_5632742 (atoms : Atoms) : Ideal.Paid params 1244660 5632742 122883499868 [] :=
  Ideal.Paid.append (o := params) (a := 1244660) (b := 2587549) (c := 5632742)
    (x := 55338498340) (y := 67545001528) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_5632742 (atoms : Atoms) : Ideal.Paid params 261220 5632742 229584542334 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1244660) (c := 5632742)
    (x := 106701042466) (y := 122883499868) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1244660 atoms) (M1244660_5632742 atoms)

private theorem M11515_5632742 (atoms : Atoms) : Ideal.Paid params 11515 5632742 426590420661 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 5632742)
    (x := 197005878327) (y := 229584542334) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_5632742 atoms)

private theorem M59_5632742 (atoms : Atoms) : Ideal.Paid params 59 5632742 857658255178 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 5632742)
    (x := 431067834517) (y := 426590420661) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_5632742 atoms)

private theorem budget : ticks 141581611101 ≤ params.sharpMainLo - ticks 857658255178 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 141581611101 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 857658255178) (amount := 141581611101)
    valid logRange (M59_5632742 atoms) budget

end Ideal.G649
