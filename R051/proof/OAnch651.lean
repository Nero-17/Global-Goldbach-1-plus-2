import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G651 and Blocks.VerifiedGroups.V651. -/
namespace Ideal.G651

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2254857830400000000,2308974418329600000,59,5632742⟩
def heads : Array DesignQuote := #[
  ⟨1,4,364150150471308544,121506592332673657,7856166570104775939721534⟩,
  ⟨1,5,705491858715256273,192465166595193049,7297762573700269806751130⟩,
  ⟨2,5,908032636971589357,217659446895143755,7162975402154354533275516⟩,
  ⟨2,6,1654706816640926633,341976477141023938,6740562034184566488722474⟩,
  ⟨2,7,2668635251363735256,501752862334382210,6401187191542172675149944⟩,
  ⟨2,8,3994470376716398949,699951249791848276,6149774106954093699137800⟩,
  ⟨2,9,5677308046984360526,938740623512202415,5969114909841473726259248⟩,
  ⟨2,10,7687840145350177442,1216067606162597665,5812878072916428800497231⟩,
  ⟨2,11,10085621771079861947,1534646978431390817,5692308363922647215229523⟩,
  ⟨2,12,12861484119462820231,1893728919176400993,5591016367161060678139065⟩,
  ⟨2,13,16002100228507971982,2292663996679031594,5500737005673392738705706⟩,
  ⟨2,14,19538679886617560477,2732554169686412525,5423689942451348264552624⟩,
  ⟨3,13,26773446904732638099,3342014620880786735,5316884008629229966582091⟩,
  ⟨3,14,32994154928811598584,4029407548197342188,5221283595076873094713308⟩,
  ⟨3,15,39989698104273891427,4786401876966590295,5140336443957555839991833⟩,
  ⟨4,15,71728863710806159593,7465157154427337967,5068122548888007722424875⟩,
  ⟨5,15,127435547107725506298,11653682024100149824,5032922797212420565427797⟩,
  ⟨6,15,224904700189109505048,18189218055452356536,5016754315672718902290710⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8679355724,158083058⟩,
  ⟨35,66,17,.progression 14,8393425659,148463507⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7632912614,124317507⟩,
  ⟨70,72,17,.progression 14,7196925249,111477792⟩,
  ⟨72,75,17,.progression 14,6999246244,105933254⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 13,6463131183,91573240⟩,
  ⟨79,80,17,.progression 13,6150267128,83623755⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 12,5731422518,73547790⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 11,5256513301,62685492⟩,
  ⟨84,85,17,.progression 10,9998676848,114302115⟩,
  ⟨85,86,17,.progression 10,9442245685,102774867⟩,
  ⟨86,87,17,.progression 10,4511687503,47263071⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87679855104 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,16,.progression 8,7903528033,74010945⟩,
  ⟨90,91,16,.progression 8,3719932500,33084696⟩,
  ⟨91,92,16,.progression 8,3665499444,32193093⟩,
  ⟨92,93,16,.progression 7,6794252800,56019816⟩,
  ⟨93,94,16,.progression 7,3245511509,25743471⟩,
  ⟨94,95,16,.progression 7,3126345111,24037707⟩,
  ⟨95,96,16,.progression 7,5996027847,44545212⟩,
  ⟨96,97,16,.progression 6,5661984541,40153772⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10457003894,69416192⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2416002661,15033126⟩,
  ⟨129,130,16,.progression 5,6760843422,39695532⟩,
  ⟨130,131,16,.progression 5,6439607421,36330905⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66676803650 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2032923131,10980641⟩,
  ⟨132,133,16,.progression 5,3926570998,20642233⟩,
  ⟨133,134,16,.progression 4,5625139957,28511869⟩,
  ⟨134,135,16,.progression 4,3621942829,17836236⟩,
  ⟨135,136,16,.progression 4,1743178940,8320816⟩,
  ⟨136,137,16,.progression 4,6554067303,29795901⟩,
  ⟨137,138,16,.progression 4,1545324491,6716748⟩,
  ⟨138,139,16,.progression 3,4458391356,18822683⟩,
  ⟨139,140,16,.progression 3,4270465877,17400479⟩,
  ⟨140,141,16,.progression 3,4062398343,15899297⟩,
  ⟨141,142,16,.progression 3,3886722928,14691210⟩,
  ⟨142,143,16,.progression 3,3696506081,13445273⟩,
  ⟨143,144,15,.progression 2,4704238424,16516539⟩,
  ⟨144,145,15,.progression 2,5589644834,18820511⟩,
  ⟨145,146,15,.progression 2,3173772250,10220464⟩,
  ⟨146,147,15,.progression 2,3061737902,9585088⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62211231632 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2920275023,8805220⟩,
  ⟨148,149,15,.progression 1,2778326322,8055926⟩,
  ⟨149,150,15,.progression 1,4442966337,12480907⟩,
  ⟨150,151,15,.progression 1,5073006175,13734024⟩,
  ⟨151,152,15,.progression 1,4009229788,10449849⟩,
  ⟨152,153,15,.progression 0,3846548865,9733882⟩,
  ⟨153,154,15,.progression 0,2929441651,7124643⟩,
  ⟨154,155,15,.progression 0,4180480192,9776697⟩,
  ⟨155,156,15,.progression 0,2677521066,6072318⟩,
  ⟨156,157,15,.progression 0,4436735887,9662935⟩,
  ⟨157,158,15,.progression 0,3032725504,6400413⟩,
  ⟨158,159,15,.progression 0,3491864214,7161497⟩,
  ⟨159,160,15,.progression 0,3321880308,6591350⟩,
  ⟨160,161,15,.progression 21,3693588471,7065275⟩,
  ⟨161,162,15,.progression 21,4523996247,8326945⟩,
  ⟨162,163,15,.progression 21,3827799541,6782812⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59324610284 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2747355560,4710848⟩,
  ⟨192,193,15,.progression 21,3488110918,5773380⟩,
  ⟨193,194,15,.progression 21,3333755393,5347216⟩,
  ⟨194,195,15,.progression 21,3609262094,5642071⟩,
  ⟨195,196,15,.progression 21,2279100090,3442126⟩,
  ⟨196,197,14,.progression 21,5056567818,7415206⟩,
  ⟨197,198,14,.progression 21,3096970789,4425079⟩,
  ⟨198,199,14,.progression 21,4273194844,5968241⟩,
  ⟨199,200,14,.progression 21,3121045816,4257486⟩,
  ⟨200,201,14,.progression 21,2988166369,4003976⟩,
  ⟨201,202,14,.progression 20,3131586501,4089055⟩,
  ⟨202,256,14,.progression 20,2991176994,3793949⟩,
  ⟨256,257,14,.progression 20,3892561697,4800689⟩,
  ⟨257,258,14,.progression 20,2734104565,3290704⟩,
  ⟨258,260,14,.progression 20,3542621329,4150586⟩,
  ⟨260,261,14,.progression 20,3829470444,4384942⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54190546775 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2796042368,3136754⟩,
  ⟨262,264,14,.progression 20,2869675484,3158372⟩,
  ⟨264,265,14,.progression 20,4507851836,4883840⟩,
  ⟨265,266,14,.progression 20,2799446942,2988337⟩,
  ⟨266,267,14,.progression 20,3206903818,3383525⟩,
  ⟨267,269,14,.progression 20,2548634203,2663642⟩,
  ⟨269,270,14,.progression 20,3418492583,3550089⟩,
  ⟨270,271,14,.progression 20,3410277084,3525029⟩,
  ⟨271,273,14,.progression 19,3266664170,3336824⟩,
  ⟨273,274,14,.progression 19,3396336716,3405711⟩,
  ⟨274,275,14,.progression 19,3108824967,3069746⟩,
  ⟨275,277,14,.progression 19,3103740204,3026083⟩,
  ⟨277,278,14,.progression 19,3085871751,2975731⟩,
  ⟨278,279,14,.progression 19,3068516018,2934716⟩,
  ⟨279,281,14,.progression 19,3376917459,3209939⟩,
  ⟨281,282,14,.progression 19,2803880846,2656657⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50819981444 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3296164566,3120025⟩,
  ⟨283,284,14,.progression 19,3057753852,2898521⟩,
  ⟨284,286,14,.progression 19,3120425723,2968647⟩,
  ⟨286,287,13,.progression 19,3429277745,3285964⟩,
  ⟨287,288,13,.progression 19,2929698125,2834577⟩,
  ⟨288,290,13,.progression 19,3300118018,3229554⟩,
  ⟨290,291,13,.progression 19,2607202917,2586179⟩,
  ⟨291,320,13,.progression 19,3477757793,3505030⟩,
  ⟨320,322,12,.progression 19,2889168389,2967917⟩,
  ⟨322,323,12,.progression 19,2906588228,3046109⟩,
  ⟨323,325,11,.progression 19,3438486994,3690021⟩,
  ⟨325,326,11,.progression 19,3340571842,3683280⟩,
  ⟨326,327,11,.progression 19,3134496500,3550690⟩,
  ⟨327,328,10,.progression 19,2941353334,3427921⟩,
  ⟨328,330,10,.progression 19,2978936819,3578669⟩,
  ⟨330,331,10,.progression 19,3003623155,3728570⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49903725674 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2919801899,3750391⟩,
  ⟨332,334,10,.progression 19,3323783759,4417879⟩,
  ⟨334,335,10,.progression 19,3087503341,4252532⟩,
  ⟨335,336,9,.progression 19,2994944782,4283133⟩,
  ⟨336,340,9,.progression 19,2903586981,4317413⟩,
  ⟨340,341,9,.progression 19,3302055255,5102910⟩,
  ⟨341,345,9,.progression 19,3157860864,5079190⟩,
  ⟨345,349,8,.progression 19,2832912562,4750993⟩,
  ⟨349,352,8,.progression 19,3062300852,5351963⟩,
  ⟨352,384,8,.progression 19,3098396815,5646403⟩,
  ⟨384,389,8,.progression 19,2827911637,5391194⟩,
  ⟨389,394,8,.progression 19,3109985190,6180892⟩,
  ⟨394,398,8,.progression 19,3147022568,6543956⟩,
  ⟨398,402,7,.progression 19,3150134029,6848927⟩,
  ⟨402,407,7,.progression 19,3090064449,7034656⟩,
  ⟨407,411,7,.progression 19,2855995427,6794643⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48950007485 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3049035531,7598634⟩,
  ⟨418,452,7,.progression 19,2896366138,7547547⟩,
  ⟨452,458,7,.progression 19,3197129763,8728271⟩,
  ⟨458,463,7,.progression 18,2886309614,8250972⟩,
  ⟨463,470,7,.progression 18,2949212946,8803609⟩,
  ⟨470,475,6,.progression 18,3312538878,10345487⟩,
  ⟨475,482,6,.progression 18,2979253021,9736172⟩,
  ⟨482,516,6,.progression 18,3028568577,10363157⟩,
  ⟨516,522,6,.geometry,2951233791,10408923⟩,
  ⟨522,528,6,.geometry,2973979086,9946837⟩,
  ⟨528,533,6,.geometry,3271229035,10358894⟩,
  ⟨533,540,5,.geometry,2872031875,8623611⟩,
  ⟨540,546,5,.geometry,2935557032,8365458⟩,
  ⟨546,581,5,.geometry,3070195151,8296877⟩,
  ⟨581,589,5,.geometry,3069346356,7865023⟩,
  ⟨589,596,5,.geometry,2999568928,7284891⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 48584080085 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3112656754,7163985⟩,
  ⟨604,611,5,.geometry,3063048181,6686283⟩,
  ⟨611,647,5,.geometry,2942064314,6079162⟩,
  ⟨647,654,5,.geometry,2999497039,5872517⟩,
  ⟨654,662,5,.geometry,2956611779,5484791⟩,
  ⟨662,674,4,.geometry,3144057384,5521326⟩,
  ⟨674,716,4,.geometry,3025807598,5036561⟩,
  ⟨716,728,4,.geometry,3100066155,4889844⟩,
  ⟨728,769,4,.geometry,3045028228,4553671⟩,
  ⟨769,782,4,.geometry,3004006519,4254378⟩,
  ⟨782,795,4,.geometry,3135350904,4206454⟩,
  ⟨795,837,4,.geometry,3041587150,3866013⟩,
  ⟨837,852,4,.geometry,3057843899,3679629⟩,
  ⟨852,866,4,.geometry,3067415735,3492354⟩,
  ⟨866,910,4,.geometry,3059220279,3295522⟩,
  ⟨910,924,4,.geometry,3053829306,3111891⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 48885285605 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3154611824,3046456⟩,
  ⟨968,981,3,.geometry,3094027300,2830811⟩,
  ⟨981,1024,3,.geometry,3139226313,2720622⟩,
  ⟨1024,1037,3,.geometry,3039261323,2496363⟩,
  ⟨1037,1051,3,.geometry,3195331785,2484261⟩,
  ⟨1051,1097,3,.geometry,3066602400,2257560⟩,
  ⟨1097,1155,3,.geometry,3051688936,2126852⟩,
  ⟨1155,1182,3,.geometry,3161773409,2083843⟩,
  ⟨1182,1238,3,.geometry,3139504028,1957432⟩,
  ⟨1238,1291,2,.geometry,3166460563,1869401⟩,
  ⟨1291,1345,2,.geometry,3112020974,1741588⟩,
  ⟨1345,1372,2,.geometry,3208168705,1701644⟩,
  ⟨1372,1377,2,.geometry,3137993019,1576348⟩,
  ⟨1377,1410,2,.geometry,3120387366,1486201⟩,
  ⟨1410,1415,2,.geometry,3198581667,1442000⟩,
  ⟨1415,1420,2,.geometry,3122114070,1333412⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 50140908476 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,1,.geometry,3208626113,1297705⟩,
  ⟨1425,1429,1,.geometry,3137045963,1202069⟩,
  ⟨1429,1433,1,.geometry,3132692652,1136661⟩,
  ⟨1433,1439,1,.geometry,3238897793,1112562⟩,
  ⟨1439,1443,1,.geometry,3252629727,1057587⟩,
  ⟨1443,1476,1,.geometry,3215196272,988796⟩,
  ⟨1476,1480,1,.geometry,3210197713,933925⟩,
  ⟨1480,1485,1,.geometry,3180076284,874613⟩,
  ⟨1485,1490,1,.geometry,3210908339,835379⟩,
  ⟨1490,1495,1,.geometry,3280313073,806124⟩,
  ⟨1495,1499,1,.geometry,3289421490,763692⟩,
  ⟨1499,1539,0,.geometry,3227895392,709271⟩,
  ⟨1539,1544,0,.geometry,3295103967,686135⟩,
  ⟨1544,1549,0,.geometry,3299480538,650561⟩,
  ⟨1549,1554,0,.geometry,3300720824,616218⟩,
  ⟨1554,1600,0,.geometry,3278181354,579075⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 51771637867 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3334175788,557395⟩,
  ⟨1605,1610,0,.geometry,3308475473,523298⟩,
  ⟨1610,1615,0,.geometry,3314422459,495568⟩,
  ⟨1615,1666,0,.geometry,3351784706,473789⟩,
  ⟨1666,1671,0,.geometry,3375123698,450857⟩,
  ⟨1671,1676,0,.geometry,3355662513,423412⟩,
  ⟨1676,1729,0,.geometry,3413694272,406819⟩,
  ⟨1729,1734,0,.geometry,3408486422,383454⟩,
  ⟨1734,1739,0,.geometry,3437355069,364873⟩,
  ⟨1739,1795,21,.geometry,3444183038,345025⟩,
  ⟨1795,1800,21,.geometry,3444012089,326717⟩,
  ⟨1800,1856,21,.geometry,3456896000,310430⟩,
  ⟨1856,1861,21,.geometry,3441241819,292577⟩,
  ⟨1861,1920,21,.geometry,3503376418,281865⟩,
  ⟨1920,1925,21,.geometry,3527130126,268386⟩,
  ⟨1925,1985,21,.geometry,3471458541,249860⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 54593632756 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3529661203,240186⟩,
  ⟨1991,1993,21,.geometry,809455702,53146⟩,
  ⟨1993,2051,21,.off,2708587827,0⟩,
  ⟨2051,2058,21,.off,3563692470,0⟩,
  ⟨2058,2122,21,.off,3595596688,0⟩,
  ⟨2122,2180,21,.off,3548163366,0⟩,
  ⟨2180,2184,21,.off,3616338984,0⟩,
  ⟨2184,2244,21,.off,3627218614,0⟩,
  ⟨2244,2306,21,.off,3645397734,0⟩,
  ⟨2306,2369,21,.off,3711369246,0⟩,
  ⟨2369,2433,21,.off,3705982965,0⟩,
  ⟨2433,2497,21,.off,3733932030,0⟩,
  ⟨2497,2561,21,.off,3763732024,0⟩,
  ⟨2561,2625,21,.off,3787306743,0⟩,
  ⟨2625,2689,21,.off,3843109474,0⟩,
  ⟨2689,2754,21,.off,3883824921,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 55073663323 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3923865167,0⟩,
  ⟨2819,2884,21,.off,3970439529,0⟩,
  ⟨2884,3009,21,.off,3985108244,0⟩,
  ⟨3009,3076,21,.off,4052262232,0⟩,
  ⟨3076,3203,21,.off,4128425918,0⟩,
  ⟨3203,3328,20,.off,4140067123,0⟩,
  ⟨3328,3396,20,.off,4147313546,0⟩,
  ⟨3396,3530,20,.off,4201973901,0⟩,
  ⟨3530,3531,20,.off,4208340656,0⟩,
  ⟨3531,3532,20,.off,4274203188,0⟩,
  ⟨3532,3534,20,.off,4276240715,0⟩,
  ⟨3534,3535,20,.off,4341464373,0⟩,
  ⟨3535,3536,20,.off,4368966071,0⟩,
  ⟨3536,3538,20,.off,4431804361,0⟩,
  ⟨3538,3539,20,.off,4466227499,0⟩,
  ⟨3539,3540,20,.off,4236798535,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5632742 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5632742 67153501058 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 128888035282 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66676803650) (y := 62211231632) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216567890386 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87679855104) (y := 128888035282) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113515157059 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59324610284) (y := 54190546775) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 100723707118 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 50819981444) (y := 49903725674) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 214238864177 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113515157059) (y := 100723707118) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 430806754563 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216567890386) (y := 214238864177) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 97534087570 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 48950007485) (y := 48584080085) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 99026194081 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 48885285605) (y := 50140908476) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 196560281651 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 97534087570) (y := 99026194081) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1244660 (atoms : Atoms) : Ideal.Paid params 261220 1244660 106365270623 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1244660)
    (x := 51771637867) (y := 54593632756) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1244660_5632742 (atoms : Atoms) : Ideal.Paid params 1244660 5632742 122227164381 [] :=
  Ideal.Paid.append (o := params) (a := 1244660) (b := 2587549) (c := 5632742)
    (x := 55073663323) (y := 67153501058) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_5632742 (atoms : Atoms) : Ideal.Paid params 261220 5632742 228592435004 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1244660) (c := 5632742)
    (x := 106365270623) (y := 122227164381) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1244660 atoms) (M1244660_5632742 atoms)

private theorem M11515_5632742 (atoms : Atoms) : Ideal.Paid params 11515 5632742 425152716655 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 5632742)
    (x := 196560281651) (y := 228592435004) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_5632742 atoms)

private theorem M59_5632742 (atoms : Atoms) : Ideal.Paid params 59 5632742 855959471218 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 5632742)
    (x := 430806754563) (y := 425152716655) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_5632742 atoms)

private theorem budget : ticks 143298210429 ≤ params.sharpMainLo - ticks 855959471218 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 143298210429 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 855959471218) (amount := 143298210429)
    valid logRange (M59_5632742 atoms) budget

end Ideal.G651
