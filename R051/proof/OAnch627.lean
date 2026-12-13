import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G627 and Blocks.VerifiedGroups.V627. -/
namespace Ideal.G627

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1000000000000000000,1040000000000000000,53,4256715⟩
def heads : Array DesignQuote := #[
  ⟨1,4,536298916570365858,178947755610781433,7705086449386843127336717⟩,
  ⟨1,5,1039006900104451786,283451366170883451,7157420990974543003089744⟩,
  ⟨2,5,1337297037303063241,320556018909076976,7025225880323298145512889⟩,
  ⟨2,6,2436954832517920833,503642822016761325,6610935846050200422213994⟩,
  ⟨2,7,3930208971041601013,738952075457710138,6278087442446173191529411⟩,
  ⟨2,8,5882820933703223786,1030846991777014497,6031509224689224585432322⟩,
  ⟨2,9,8361205242359124692,1382521922911355763,5854324242776221418835514⟩,
  ⟨2,10,11322198629883855645,1790952775615414539,5701091960295457957068205⟩,
  ⟨2,11,14853510343091471412,2260137719057056667,5582840899465148752565222⟩,
  ⟨2,12,18941637108352729134,2788972460803033654,5483496825645615728739869⟩,
  ⟨2,13,23566951762774766900,3376500556052826943,5394953605660318310053437⟩,
  ⟨2,14,28775418247871462061,4024344904772511368,5319388216675788562726568⟩,
  ⟨3,13,39430357294599589231,4921922375928702479,5214636243042936207210575⟩,
  ⟨3,14,48591850106892944194,5934274209722541610,5120874298913457387797613⟩,
  ⟨4,14,86155262124745652080,9133825048633385394,5056818606950922595656788⟩,
  ⟨5,14,150783184463971507081,14031525306827449283,5026351454223324960986369⟩,
  ⟨6,14,260918240177166903546,21466903590454457169,5012755513136554003825770⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9674365357,195334248⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8677376347,159302739⟩,
  ⟨35,66,16,.progression 13,8391685816,149727549⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 13,7631811381,125695389⟩,
  ⟨70,72,16,.progression 13,7196191273,112918050⟩,
  ⟨72,75,16,.progression 13,6998679647,107401207⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,16,.progression 11,6463019063,92739836⟩,
  ⟨79,80,16,.progression 11,6150421355,84640169⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,16,.progression 10,5731934865,74254732⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 9,5257215335,63319403⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73338033761 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 9,9999053359,115468802⟩,
  ⟨85,86,15,.progression 8,9441508575,103906962⟩,
  ⟨86,87,15,.progression 8,4510898697,47766944⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7900219636,74861103⟩,
  ⟨90,91,15,.progression 7,3718595705,33506816⟩,
  ⟨91,92,15,.progression 7,3664237524,32614609⟩,
  ⟨92,93,15,.progression 6,6792466749,56858141⟩,
  ⟨93,94,15,.progression 6,3244827642,26147932⟩,
  ⟨94,95,15,.progression 6,3125826070,24431205⟩,
  ⟨95,96,15,.progression 6,5995345582,45309729⟩,
  ⟨96,97,15,.progression 5,5661766326,40773197⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10457778042,70546529⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75184715876 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 5,2416474439,15308295⟩,
  ⟨129,130,15,.progression 4,6762945762,40558681⟩,
  ⟨130,131,15,.progression 4,6442164905,37124574⟩,
  ⟨131,132,15,.progression 4,2033937261,11221896⟩,
  ⟨132,133,15,.progression 4,3928798323,21097569⟩,
  ⟨133,134,15,.progression 4,5628860434,29186384⟩,
  ⟨134,135,15,.progression 4,3624607566,18311934⟩,
  ⟨135,136,15,.progression 3,1744609186,8545049⟩,
  ⟨136,137,15,.progression 3,6560395566,30577830⟩,
  ⟨137,138,14,.progression 3,1546983298,6888064⟩,
  ⟨138,139,14,.progression 3,4462493632,19293775⟩,
  ⟨139,140,14,.progression 2,4273641737,17892677⟩,
  ⟨140,141,14,.progression 2,4064546759,16327002⟩,
  ⟨141,142,14,.progression 2,3888002171,15066926⟩,
  ⟨142,143,14,.progression 2,3696842419,13767269⟩,
  ⟨143,144,14,.progression 1,4703669332,16876813⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66097017528 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5589625280,19275658⟩,
  ⟨145,146,14,.progression 1,3174190408,10496596⟩,
  ⟨146,147,14,.progression 1,3062424580,9863161⟩,
  ⟨147,148,14,.progression 1,2921301632,9095883⟩,
  ⟨148,149,14,.progression 0,2779695270,8351082⟩,
  ⟨149,150,14,.progression 0,4445701925,12919031⟩,
  ⟨150,151,14,.progression 0,5076916909,14188919⟩,
  ⟨151,152,14,.progression 0,4013021233,10772073⟩,
  ⟨152,153,14,.progression 0,3850738902,10025029⟩,
  ⟨153,154,14,.progression 0,2933157305,7372701⟩,
  ⟨154,155,14,.progression 0,4186581911,10169940⟩,
  ⟨155,156,14,.progression 0,2681860739,6345005⟩,
  ⟨156,157,14,.progression 20,4444951547,10089575⟩,
  ⟨157,158,14,.progression 20,3038936084,6662993⟩,
  ⟨158,159,14,.progression 20,3499688679,7432865⟩,
  ⟨159,160,14,.progression 20,3330135806,6814537⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59188803258 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,14,.progression 20,3703684116,7321430⟩,
  ⟨161,162,14,.progression 20,4537553830,8674012⟩,
  ⟨162,163,13,.progression 20,3839543457,7106086⟩,
  ⟨163,192,13,.progression 20,2754834245,4962459⟩,
  ⟨192,193,13,.progression 20,3496195500,6121481⟩,
  ⟨193,194,13,.progression 20,3340172990,5706155⟩,
  ⟨194,195,13,.progression 20,3614954443,6055583⟩,
  ⟨195,196,13,.progression 20,2281517897,3726325⟩,
  ⟨196,197,13,.progression 20,5061558316,8095322⟩,
  ⟨197,198,13,.progression 19,3100812990,4835290⟩,
  ⟨198,199,13,.progression 19,4279574060,6483263⟩,
  ⟨199,200,13,.progression 19,3126643668,4592419⟩,
  ⟨200,201,13,.progression 19,2994319613,4292173⟩,
  ⟨201,202,13,.progression 19,3139007488,4386992⟩,
  ⟨202,256,13,.progression 19,2999190382,4099766⟩,
  ⟨256,257,13,.progression 19,3904279033,5227950⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56265528734 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2743210561,3610525⟩,
  ⟨258,260,13,.progression 19,3555834398,4596545⟩,
  ⟨260,261,13,.progression 19,3845245050,4900033⟩,
  ⟨261,262,13,.progression 19,2808679510,3537459⟩,
  ⟨262,264,13,.progression 19,2883902177,3597097⟩,
  ⟨264,265,13,.progression 19,4532132161,5615025⟩,
  ⟨265,266,13,.progression 19,2815903401,3472235⟩,
  ⟨266,267,13,.progression 18,3227331018,3930622⟩,
  ⟨267,269,13,.progression 18,2566212814,3069471⟩,
  ⟨269,270,13,.progression 18,3443779679,4060510⟩,
  ⟨270,271,13,.progression 18,3437548465,3996837⟩,
  ⟨271,273,13,.progression 18,3294596329,3791960⟩,
  ⟨273,274,13,.progression 18,3427584648,3910194⟩,
  ⟨274,275,13,.progression 18,3139454963,3560118⟩,
  ⟨275,277,13,.progression 18,3136365284,3544385⟩,
  ⟨277,278,13,.progression 18,3120559319,3522551⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 52041055344 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,13,.progression 18,3105270670,3510033⟩,
  ⟨279,281,13,.progression 18,3420125392,3881488⟩,
  ⟨281,282,13,.progression 18,2841933662,3244490⟩,
  ⟨282,283,12,.progression 18,3341993497,3850907⟩,
  ⟨283,284,12,.progression 18,3100203194,3613097⟩,
  ⟨284,286,11,.progression 18,3160878870,3735897⟩,
  ⟨286,287,11,.progression 18,3472641769,4177454⟩,
  ⟨287,288,11,.progression 18,2965879409,3639092⟩,
  ⟨288,290,11,.progression 18,3339914603,4183440⟩,
  ⟨290,291,10,.progression 18,2636114280,3379077⟩,
  ⟨291,320,10,.progression 18,3512676020,4618521⟩,
  ⟨320,322,10,.progression 18,2916668297,3943358⟩,
  ⟨322,323,10,.progression 18,2933594913,4077221⟩,
  ⟨323,325,10,.progression 18,3472846752,4975393⟩,
  ⟨325,326,9,.progression 18,3374374413,5002607⟩,
  ⟨326,327,9,.progression 18,3166090537,4853438⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 50825891791 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,9,.progression 18,2971081568,4713576⟩,
  ⟨328,330,9,.progression 18,3010968339,4948223⟩,
  ⟨330,331,8,.progression 18,3036998377,5183113⟩,
  ⟨331,332,8,.progression 18,2951705829,5239404⟩,
  ⟨332,334,8,.progression 18,3359480815,6199480⟩,
  ⟨334,335,8,.progression 18,3120055303,5992377⟩,
  ⟨335,336,8,.progression 18,3028142259,6058963⟩,
  ⟨336,340,8,.progression 18,2937596398,6129527⟩,
  ⟨340,341,7,.progression 18,3341320248,7268056⟩,
  ⟨341,345,7,.progression 18,3194230964,7256082⟩,
  ⟨345,349,7,.progression 18,2865686039,6806289⟩,
  ⟨349,352,7,.progression 18,3099222460,7686229⟩,
  ⟨352,384,7,.progression 18,3137336355,8127514⟩,
  ⟨384,389,7,.progression 18,2865062752,7777304⟩,
  ⟨389,394,7,.progression 18,3152534941,8932943⟩,
  ⟨394,398,7,.progression 18,3192008999,9474797⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 49371225523 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,6,.progression 18,3197211401,9932131⟩,
  ⟨402,407,6,.progression 18,3137462721,10216475⟩,
  ⟨407,411,6,.progression 17,2900925115,9874456⟩,
  ⟨411,418,6,.progression 17,3098315668,11029818⟩,
  ⟨418,452,6,.progression 17,2944427787,10944475⟩,
  ⟨452,458,6,.progression 17,3251680777,12644504⟩,
  ⟨458,463,5,.progression 17,2934923238,11945344⟩,
  ⟨463,470,5,.geometry,2996006516,12390289⟩,
  ⟨470,475,5,.geometry,3363998224,13183703⟩,
  ⟨475,482,5,.geometry,3026290065,11245419⟩,
  ⟨482,516,5,.geometry,3077195394,10833277⟩,
  ⟨516,522,5,.geometry,2999422915,10016186⟩,
  ⟨522,528,5,.geometry,3023390250,9571535⟩,
  ⟨528,533,5,.geometry,3326580485,9968045⟩,
  ⟨533,540,5,.geometry,2924100178,8298235⟩,
  ⟨540,546,5,.geometry,2994082872,8049822⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 49366157320 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3136821050,7983829⟩,
  ⟨581,589,4,.geometry,3136097782,7568269⟩,
  ⟨589,596,4,.geometry,3064951202,7010026⟩,
  ⟨596,604,4,.geometry,3180665267,6893682⟩,
  ⟨604,611,4,.geometry,3130135956,6434004⟩,
  ⟨611,647,4,.geometry,3006671831,5849790⟩,
  ⟨647,654,4,.geometry,3065542869,5650942⟩,
  ⟨654,662,4,.geometry,3021895100,5277846⟩,
  ⟨662,674,4,.geometry,3214732244,5313002⟩,
  ⟨674,716,4,.geometry,3099963310,4846528⟩,
  ⟨716,728,4,.geometry,3182609024,4705346⟩,
  ⟨728,769,3,.geometry,3127577092,4381857⟩,
  ⟨769,782,3,.geometry,3084652611,4093857⟩,
  ⟨782,795,3,.geometry,3218673075,4047741⟩,
  ⟨795,837,3,.geometry,3121565740,3720146⟩,
  ⟨837,852,3,.geometry,3137352864,3540794⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 50017224676 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,3,.geometry,3146232992,3360585⟩,
  ⟨866,910,3,.geometry,3136858613,3171179⟩,
  ⟨910,924,3,.geometry,3130329205,2994477⟩,
  ⟨924,968,3,.geometry,3238783345,2931510⟩,
  ⟨968,981,2,.geometry,3181559942,2724002⟩,
  ⟨981,1024,2,.geometry,3225978896,2617970⟩,
  ⟨1024,1037,2,.geometry,3121206735,2402173⟩,
  ⟨1037,1051,2,.geometry,3279206316,2390528⟩,
  ⟨1051,1097,2,.geometry,3144849493,2172381⟩,
  ⟨1097,1155,2,.geometry,3127233646,2046605⟩,
  ⟨1155,1182,2,.geometry,3237507197,2005218⟩,
  ⟨1182,1238,1,.geometry,3210824986,1883576⟩,
  ⟨1238,1291,1,.geometry,3235697466,1798867⟩,
  ⟨1291,1345,1,.geometry,3183514925,1675877⟩,
  ⟨1345,1372,1,.geometry,3285575908,1637440⟩,
  ⟨1372,1377,1,.geometry,3217523102,1516871⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 51140212026 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3203329703,1430125⟩,
  ⟨1410,1415,1,.geometry,3287834693,1387592⟩,
  ⟨1415,1420,1,.geometry,3213449709,1283101⟩,
  ⟨1420,1425,1,.geometry,3308538116,1248742⟩,
  ⟨1425,1429,1,.geometry,3242197468,1156714⟩,
  ⟨1429,1433,1,.geometry,3245509258,1093774⟩,
  ⟨1433,1439,0,.geometry,3357169352,1070584⟩,
  ⟨1439,1443,0,.geometry,3368528788,1017684⟩,
  ⟨1443,1476,0,.geometry,3326783784,951488⟩,
  ⟨1476,1480,0,.geometry,3318549372,898687⟩,
  ⟨1480,1485,0,.geometry,3284244119,841613⟩,
  ⟨1485,1490,0,.geometry,3312827293,803860⟩,
  ⟨1490,1495,0,.geometry,3380913671,775709⟩,
  ⟨1495,1499,0,.geometry,3386678621,734877⟩,
  ⟨1499,1539,0,.geometry,3327682743,682510⟩,
  ⟨1539,1544,0,.geometry,3404757196,660247⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 52985031193 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,0,.geometry,3417481730,626015⟩,
  ⟨1549,1554,0,.geometry,3427272613,592967⟩,
  ⟨1554,1600,0,.geometry,3412727042,557226⟩,
  ⟨1600,1605,0,.geometry,3480300728,536364⟩,
  ⟨1605,1610,0,.geometry,3463041287,503554⟩,
  ⟨1610,1615,20,.geometry,3464294333,476870⟩,
  ⟨1615,1666,20,.geometry,3497873587,455913⟩,
  ⟨1666,1671,20,.geometry,3516511726,433846⟩,
  ⟨1671,1676,20,.geometry,3490333747,407437⟩,
  ⟨1676,1729,20,.geometry,3544508288,391470⟩,
  ⟨1729,1734,20,.geometry,3532698543,368986⟩,
  ⟨1734,1739,20,.geometry,3555934783,351106⟩,
  ⟨1739,1795,20,.geometry,3557587808,332008⟩,
  ⟨1795,1800,20,.geometry,3565921765,314390⟩,
  ⟨1800,1804,20,.geometry,2799535250,234428⟩,
  ⟨1804,1856,20,.off,788025328,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 52520631138 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3581084738,0⟩,
  ⟨1861,1920,20,.off,3655474407,0⟩,
  ⟨1920,1925,20,.off,3690490073,0⟩,
  ⟨1925,1985,20,.off,3642612128,0⟩,
  ⟨1985,1991,20,.off,3714664382,0⟩,
  ⟨1991,2051,20,.off,3714490496,0⟩,
  ⟨2051,2058,20,.off,3773939810,0⟩,
  ⟨2058,2122,20,.off,3820217130,0⟩,
  ⟨2122,2180,20,.off,3782534601,0⟩,
  ⟨2180,2184,20,.off,3868643285,0⟩,
  ⟨2184,2244,20,.off,3894198688,0⟩,
  ⟨2244,2306,20,.off,3928160042,0⟩,
  ⟨2306,2369,20,.off,4014394274,0⟩,
  ⟨2369,2433,20,.off,4024210678,0⟩,
  ⟨2433,2497,20,.off,4070733629,0⟩,
  ⟨2497,2561,20,.off,4120002052,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 61295850413 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4143029192,0⟩,
  ⟨2625,2689,19,.off,4191496686,0⟩,
  ⟨2689,2754,19,.off,4222874940,0⟩,
  ⟨2754,2819,19,.off,4252966536,0⟩,
  ⟨2819,2884,19,.off,4289496604,0⟩,
  ⟨2884,3009,19,.off,4291074641,0⟩,
  ⟨3009,3076,19,.off,4348555686,0⟩,
  ⟨3076,3203,19,.off,4414899567,0⟩,
  ⟨3203,3328,19,.off,4436164565,0⟩,
  ⟨3328,3396,19,.off,4460157997,0⟩,
  ⟨3396,3530,19,.off,4535798577,0⟩,
  ⟨3530,3531,19,.off,4560093105,0⟩,
  ⟨3531,3532,19,.off,4649731042,0⟩,
  ⟨3532,3533,19,.off,942392055,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4256715 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 4256715 57738731193 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141281733404 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75184715876) (y := 66097017528) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 214619767165 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73338033761) (y := 141281733404) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 115454331992 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59188803258) (y := 56265528734) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 102866947135 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 52041055344) (y := 50825891791) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 218321279127 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 115454331992) (y := 102866947135) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 432941046292 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 214619767165) (y := 218321279127) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 98737382843 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 49371225523) (y := 49366157320) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 101157436702 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 50017224676) (y := 51140212026) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 199894819545 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 98737382843) (y := 101157436702) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 105505662331 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 52985031193) (y := 52520631138) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_4256715 (atoms : Atoms) : Ideal.Paid params 1023986 4256715 119034581606 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 4256715)
    (x := 61295850413) (y := 57738731193) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_4256715 (atoms : Atoms) : Ideal.Paid params 225653 4256715 224540243937 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 4256715)
    (x := 105505662331) (y := 119034581606) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_4256715 atoms)

private theorem M9948_4256715 (atoms : Atoms) : Ideal.Paid params 9948 4256715 424435063482 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 4256715)
    (x := 199894819545) (y := 224540243937) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_4256715 atoms)

private theorem M53_4256715 (atoms : Atoms) : Ideal.Paid params 53 4256715 857376109774 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 4256715)
    (x := 432941046292) (y := 424435063482) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_4256715 atoms)

private theorem budget : ticks 142116938903 ≤ params.sharpMainLo - ticks 857376109774 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 142116938903 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 857376109774) (amount := 142116938903)
    valid logRange (M53_4256715 atoms) budget

end Ideal.G627
