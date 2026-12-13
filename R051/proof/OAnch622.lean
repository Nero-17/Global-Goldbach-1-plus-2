import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G622 and Blocks.VerifiedGroups.V622. -/
namespace Ideal.G622

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨843648000000000000,877393920000000000,53,3628001⟩
def heads : Array DesignQuote := #[
  ⟨1,4,583883606606201849,194825417318699211,7705086450882296943713689⟩,
  ⟨1,5,1131195826025299545,308601415621614104,7157420992363702308008549⟩,
  ⟨2,5,1455952626888084131,348998286929165909,7025225881686800154562481⟩,
  ⟨2,6,2653180774895750672,548330000809862592,6610935847333294298673464⟩,
  ⟨2,7,4278928253195422720,804517754291931632,6278087443664665662318185⟩,
  ⟨2,8,6404791422602533087,1122311898683474815,6031509225859859535192321⟩,
  ⟨2,9,9103077627946815269,1505190214116478583,5854324243912467142835746⟩,
  ⟨2,10,12326793815820391618,1949860285849450006,5701091961401963352633024⟩,
  ⟨2,11,16171431492675161966,2460675032274584265,5582840900548703205091189⟩,
  ⟨2,12,20622289268144900866,3036432179390650148,5483496826709888830523862⟩,
  ⟨2,13,25657998502649966236,3676090419041715125,5394953606707406361791449⟩,
  ⟨2,14,31328601423260133663,4381416647728256917,5319388217708210387150295⟩,
  ⟨3,13,42928931058203546445,5358634298751603034,5214636244055027080155525⟩,
  ⟨3,14,52903304127259412239,6460810002599056587,5120874299907350326416918⟩,
  ⟨4,14,93799639658643087617,9944250324583418016,5056818607932383184602241⟩,
  ⟨5,14,164161863252190182187,15276513327534822100,5026351455198872284698536⟩,
  ⟨6,14,284068973547846837017,23371617242561228037,5012755514109462537938494⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9677422116,196179473⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8680454713,160159592⟩,
  ⟨35,66,16,.progression 13,8394771059,150588051⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 13,7634915376,126566014⟩,
  ⟨70,72,16,.progression 12,7199306686,113751056⟩,
  ⟨72,75,16,.progression 12,7001800737,108129268⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,16,.progression 11,6466155857,93305220⟩,
  ⟨79,80,16,.progression 10,6153567966,85133772⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 10,5734961017,74731313⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 9,5259117004,63712739⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73374729029 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 8,10002869642,116240607⟩,
  ⟨85,86,15,.progression 8,9445339456,104544400⟩,
  ⟨86,87,15,.progression 8,4512819957,48087508⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7904096218,75369748⟩,
  ⟨90,91,15,.progression 7,3720541648,33763073⟩,
  ⟨91,92,15,.progression 7,3666185445,32871349⟩,
  ⟨92,93,15,.progression 6,6796381827,57251559⟩,
  ⟨93,94,15,.progression 6,3246791008,26345774⟩,
  ⟨94,95,15,.progression 6,3127794240,24629980⟩,
  ⟨95,96,15,.progression 5,5999292689,45620452⟩,
  ⟨96,97,15,.progression 5,5665727948,41067057⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10465742182,71140179⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75230513946 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 5,2418475563,15458171⟩,
  ⟨129,130,15,.progression 4,6768975631,40876130⟩,
  ⟨130,131,15,.progression 4,6448213355,37443963⟩,
  ⟨131,132,15,.progression 4,2035960328,11329082⟩,
  ⟨132,133,15,.progression 4,3932853413,21312872⟩,
  ⟨133,134,15,.progression 4,5634960683,29511179⟩,
  ⟨134,135,15,.progression 3,3628683294,18467993⟩,
  ⟨135,136,15,.progression 3,1746651920,8617356⟩,
  ⟨136,137,14,.progression 3,6567447662,30869309⟩,
  ⟨137,138,14,.progression 3,1548216554,6961465⟩,
  ⟨138,139,14,.progression 2,4466203157,19511031⟩,
  ⟨139,140,14,.progression 2,4277362013,18028570⟩,
  ⟨140,141,14,.progression 2,4068279485,16463764⟩,
  ⟨141,142,14,.progression 2,3891745938,15204457⟩,
  ⟨142,143,14,.progression 1,3700598704,13891936⟩,
  ⟨143,144,14,.progression 1,4708693227,17035857⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66164304062 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5595926086,19475756⟩,
  ⟨145,146,14,.progression 1,3177984542,10617498⟩,
  ⟨146,147,14,.progression 1,3066227675,9984616⟩,
  ⟨147,148,14,.progression 0,2925116467,9216884⟩,
  ⟨148,149,14,.progression 0,2783522481,8425514⟩,
  ⟨149,150,14,.progression 0,4452097746,13043752⟩,
  ⟨150,151,14,.progression 0,5084616587,14339548⟩,
  ⟨151,152,14,.progression 0,4019459588,10898454⟩,
  ⟨152,153,14,.progression 0,3857194448,10152081⟩,
  ⟨153,154,14,.progression 0,2938338080,7474981⟩,
  ⟨154,155,14,.progression 0,4194377906,10324329⟩,
  ⟨155,156,14,.progression 20,2687071393,6419939⟩,
  ⟨156,157,14,.progression 20,4454101942,10191234⟩,
  ⟨157,158,14,.progression 20,3045490396,6736028⟩,
  ⟨158,159,14,.progression 20,3507574527,7520985⟩,
  ⟨159,160,14,.progression 20,3338046613,6903233⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59288871309 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,14,.progression 20,3712941490,7425556⟩,
  ⟨161,162,13,.progression 20,4546715095,8808731⟩,
  ⟨162,163,13,.progression 20,3845935633,7226597⟩,
  ⟨163,192,13,.progression 20,2759642733,5053353⟩,
  ⟨192,193,13,.progression 20,3502628157,6243430⟩,
  ⟨193,194,13,.progression 20,3346625408,5828806⟩,
  ⟨194,195,13,.progression 20,3622232277,6194236⟩,
  ⟨195,196,13,.progression 20,2286387603,3819393⟩,
  ⟨196,197,13,.progression 19,5072959308,8273764⟩,
  ⟨197,198,13,.progression 19,3108165756,4915153⟩,
  ⟨198,199,13,.progression 19,4290226942,6599309⟩,
  ⟨199,200,13,.progression 19,3134866262,4682283⟩,
  ⟨200,201,13,.progression 19,3002565820,4382541⟩,
  ⟨201,202,13,.progression 19,3148107244,4487014⟩,
  ⟨202,256,13,.progression 19,3008317588,4200374⟩,
  ⟨256,257,13,.progression 19,3916763412,5365956⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56398587224 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2752391636,3712282⟩,
  ⟨258,260,13,.progression 19,3568395908,4736198⟩,
  ⟨260,261,13,.progression 19,3859525438,5059245⟩,
  ⟨261,262,13,.progression 19,2819632776,3659913⟩,
  ⟨262,264,13,.progression 19,2895734996,3729760⟩,
  ⟨264,265,13,.progression 19,4551628520,5834182⟩,
  ⟨265,266,13,.progression 18,2828658913,3589553⟩,
  ⟨266,267,13,.progression 18,3242683835,4040881⟩,
  ⟨267,269,13,.progression 18,2579046238,3161914⟩,
  ⟨269,270,13,.progression 18,3461796439,4190641⟩,
  ⟨270,271,13,.progression 18,3456483090,4134019⟩,
  ⟨271,273,13,.progression 18,3313583805,3929893⟩,
  ⟨273,274,13,.progression 18,3448362866,4061587⟩,
  ⟨274,275,13,.progression 18,3159426709,3706047⟩,
  ⟨275,277,13,.progression 18,3157265126,3697509⟩,
  ⟨277,278,13,.progression 18,3142395836,3682992⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 52301938747 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,13,.progression 18,3128046816,3677833⟩,
  ⟨279,281,12,.progression 18,3445639678,4076255⟩,
  ⟨281,282,12,.progression 18,2861726257,3414195⟩,
  ⟨282,283,11,.progression 18,3363078843,4060975⟩,
  ⟨283,284,11,.progression 18,3117776452,3817702⟩,
  ⟨284,286,11,.progression 18,3179544584,3954850⟩,
  ⟨286,287,11,.progression 18,3494204473,4431028⟩,
  ⟨287,288,10,.progression 18,2983904016,3867259⟩,
  ⟨288,290,10,.progression 18,3358921138,4453300⟩,
  ⟨290,291,10,.progression 18,2651800625,3602889⟩,
  ⟨291,320,10,.progression 18,3534608890,4932180⟩,
  ⟨320,322,10,.progression 18,2935800334,4217606⟩,
  ⟨322,323,9,.progression 18,2952746711,4366656⟩,
  ⟨323,325,9,.progression 18,3493844547,5335650⟩,
  ⟨325,326,9,.progression 18,3395260186,5371849⟩,
  ⟨326,327,9,.progression 18,3186644481,5217599⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 51152345857 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,8,.progression 18,2991198923,5072570⟩,
  ⟨328,330,8,.progression 18,3029727534,5330272⟩,
  ⟨330,331,8,.progression 18,3055171581,5588501⟩,
  ⟨331,332,8,.progression 18,2970255488,5654059⟩,
  ⟨332,334,8,.progression 18,3381614912,6695260⟩,
  ⟨334,335,8,.progression 18,3141612947,6476221⟩,
  ⟨335,336,7,.progression 18,3049771647,6552521⟩,
  ⟨336,340,7,.progression 18,2956560775,6632898⟩,
  ⟨340,341,7,.progression 18,3362091697,7869208⟩,
  ⟨341,345,7,.progression 18,3215065951,7860232⟩,
  ⟨345,349,7,.progression 18,2885311309,7376466⟩,
  ⟨349,352,7,.progression 18,3121462538,8333574⟩,
  ⟨352,384,7,.progression 18,3160924605,8815366⟩,
  ⟨384,389,7,.progression 18,2887696830,8438619⟩,
  ⟨389,394,6,.progression 18,3178358579,9695490⟩,
  ⟨394,398,6,.progression 18,3215214035,10286687⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 49718717295 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,6,.progression 18,3219272586,10786048⟩,
  ⟨402,407,6,.progression 17,3160184662,11093389⟩,
  ⟨407,411,6,.progression 17,2922920974,10705929⟩,
  ⟨411,418,6,.progression 17,3122962975,11963278⟩,
  ⟨418,452,5,.progression 17,2968457998,11874787⟩,
  ⟨452,458,5,.progression 17,3274744379,13723789⟩,
  ⟨458,463,5,.geometry,2954544022,12737393⟩,
  ⟨463,470,5,.geometry,3017008397,12339510⟩,
  ⟨470,475,5,.geometry,3388747888,13129673⟩,
  ⟨475,482,5,.geometry,3049637114,11199332⟩,
  ⟨482,516,5,.geometry,3102095960,10788880⟩,
  ⟨516,522,5,.geometry,3024843322,9975137⟩,
  ⟨522,528,5,.geometry,3050228195,9532308⟩,
  ⟨528,533,5,.geometry,3357538025,9927193⟩,
  ⟨533,540,5,.geometry,2952600178,8264227⟩,
  ⟨540,546,4,.geometry,3020505255,8016832⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 49762349635 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3160268246,7951109⟩,
  ⟨581,589,4,.geometry,3160675337,7537252⟩,
  ⟨589,596,4,.geometry,3090134559,6981297⟩,
  ⟨596,604,4,.geometry,3208056174,6865430⟩,
  ⟨604,611,4,.geometry,3158355915,6407636⟩,
  ⟨611,647,4,.geometry,3035084679,5825816⟩,
  ⟨647,654,4,.geometry,3095867895,5627783⟩,
  ⟨654,662,4,.geometry,3053171954,5256216⟩,
  ⟨662,674,4,.geometry,3249563835,5291228⟩,
  ⟨674,716,3,.geometry,3132584699,4826665⟩,
  ⟨716,728,3,.geometry,3209869456,4686062⟩,
  ⟨728,769,3,.geometry,3153293319,4363899⟩,
  ⟨769,782,3,.geometry,3111244152,4077079⟩,
  ⟨782,795,3,.geometry,3247742770,4031152⟩,
  ⟨795,837,3,.geometry,3151086427,3704899⟩,
  ⟨837,852,3,.geometry,3168424067,3526283⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 50472383290 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,3,.geometry,3178864040,3346812⟩,
  ⟨866,910,3,.geometry,3170910613,3158183⟩,
  ⟨910,924,3,.geometry,3165883655,2982205⟩,
  ⟨924,968,2,.geometry,3269345694,2919496⟩,
  ⟨968,981,2,.geometry,3205720942,2712839⟩,
  ⟨981,1024,2,.geometry,3251669217,2607241⟩,
  ⟨1024,1037,2,.geometry,3147248312,2392328⟩,
  ⟨1037,1051,2,.geometry,3307889646,2380731⟩,
  ⟨1051,1097,2,.geometry,3173665458,2163478⟩,
  ⟨1097,1155,1,.geometry,3156917039,2038217⟩,
  ⟨1155,1182,1,.geometry,3266832558,1997000⟩,
  ⟨1182,1238,1,.geometry,3239783708,1875857⟩,
  ⟨1238,1291,1,.geometry,3266257080,1791495⟩,
  ⟨1291,1345,1,.geometry,3215007191,1669009⟩,
  ⟨1345,1372,1,.geometry,3319607343,1630729⟩,
  ⟨1372,1377,1,.geometry,3252422982,1510655⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 51625201753 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3239663970,1424264⟩,
  ⟨1410,1415,1,.geometry,3326866953,1381906⟩,
  ⟨1415,1420,1,.geometry,3253329003,1277843⟩,
  ⟨1420,1425,1,.geometry,3351465232,1243624⟩,
  ⟨1425,1429,0,.geometry,3283448853,1151974⟩,
  ⟨1429,1433,0,.geometry,3277582228,1089292⟩,
  ⟨1433,1439,0,.geometry,3387293178,1066197⟩,
  ⟨1439,1443,0,.geometry,3400191260,1013513⟩,
  ⟨1443,1476,0,.geometry,3359544969,947588⟩,
  ⟨1476,1480,0,.geometry,3352765599,895004⟩,
  ⟨1480,1485,0,.geometry,3319698112,838164⟩,
  ⟨1485,1490,0,.geometry,3350230312,800566⟩,
  ⟨1490,1495,0,.geometry,3420861243,772530⟩,
  ⟨1495,1499,0,.geometry,3428524720,731866⟩,
  ⟨1499,1539,0,.geometry,3370675176,679713⟩,
  ⟨1539,1544,0,.geometry,3450713412,657541⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 53588825805 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,0,.geometry,3465677614,623450⟩,
  ⟨1549,1554,0,.geometry,3477745966,590537⟩,
  ⟨1554,1600,0,.geometry,3465208535,554942⟩,
  ⟨1600,1605,20,.geometry,3526403921,534166⟩,
  ⟨1605,1610,20,.geometry,3495638896,501490⟩,
  ⟨1610,1615,20,.geometry,3498161266,474915⟩,
  ⟨1615,1666,20,.geometry,3533679761,454044⟩,
  ⟨1666,1671,20,.geometry,3554195848,432068⟩,
  ⟨1671,1676,20,.geometry,3529482739,405767⟩,
  ⟨1676,1729,20,.geometry,3586098954,389865⟩,
  ⟨1729,1734,20,.geometry,3576053462,367474⟩,
  ⟨1734,1739,20,.geometry,3601566616,349667⟩,
  ⟨1739,1795,20,.geometry,3605301957,330647⟩,
  ⟨1795,1798,20,.geometry,2221618155,194413⟩,
  ⟨1798,1800,20,.off,1393437217,0⟩,
  ⟨1800,1856,20,.off,3640703576,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 53177177928 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3635806133,0⟩,
  ⟨1861,1920,20,.off,3713768264,0⟩,
  ⟨1920,1925,20,.off,3751896564,0⟩,
  ⟨1925,1985,20,.off,3705804332,0⟩,
  ⟨1985,1991,20,.off,3781832487,0⟩,
  ⟨1991,2051,20,.off,3784473598,0⟩,
  ⟨2051,2058,20,.off,3847986876,0⟩,
  ⟨2058,2122,20,.off,3898244816,0⟩,
  ⟨2122,2180,20,.off,3862909922,0⟩,
  ⟨2180,2184,20,.off,3954130064,0⟩,
  ⟨2184,2244,20,.off,3983639089,0⟩,
  ⟨2244,2306,20,.off,4021885239,0⟩,
  ⟨2306,2369,20,.off,4113838453,0⟩,
  ⟨2369,2433,20,.off,4127665348,0⟩,
  ⟨2433,2497,19,.off,4169345917,0⟩,
  ⟨2497,2561,19,.off,4193515557,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 62546742659 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4210375777,0⟩,
  ⟨2625,2689,19,.off,4262573738,0⟩,
  ⟨2689,2754,19,.off,4297543595,0⟩,
  ⟨2754,2819,19,.off,4331336356,0⟩,
  ⟨2819,2884,19,.off,4371840705,0⟩,
  ⟨2884,3009,19,.off,4376838942,0⟩,
  ⟨3009,3076,19,.off,4439005815,0⟩,
  ⟨3076,3203,19,.off,4510415257,0⟩,
  ⟨3203,3328,19,.off,4535958449,0⟩,
  ⟨3328,3529,19,.off,4230103933,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 3628001 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 3628001 43565992567 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141394818008 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75230513946) (y := 66164304062) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 214769547037 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73374729029) (y := 141394818008) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 115687458533 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59288871309) (y := 56398587224) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 103454284604 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 52301938747) (y := 51152345857) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 219141743137 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 115687458533) (y := 103454284604) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 433911290174 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 214769547037) (y := 219141743137) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 99481066930 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 49718717295) (y := 49762349635) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 102097585043 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 50472383290) (y := 51625201753) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 201578651973 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 99481066930) (y := 102097585043) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 106766003733 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 53588825805) (y := 53177177928) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_3628001 (atoms : Atoms) : Ideal.Paid params 1023986 3628001 106112735226 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 3628001)
    (x := 62546742659) (y := 43565992567) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_3628001 (atoms : Atoms) : Ideal.Paid params 225653 3628001 212878738959 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 3628001)
    (x := 106766003733) (y := 106112735226) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_3628001 atoms)

private theorem M9948_3628001 (atoms : Atoms) : Ideal.Paid params 9948 3628001 414457390932 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 3628001)
    (x := 201578651973) (y := 212878738959) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_3628001 atoms)

private theorem M53_3628001 (atoms : Atoms) : Ideal.Paid params 53 3628001 848368681106 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 3628001)
    (x := 433911290174) (y := 414457390932) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_3628001 atoms)

private theorem budget : ticks 151079388375 ≤ params.sharpMainLo - ticks 848368681106 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 151079388375 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 848368681106) (amount := 151079388375)
    valid logRange (M53_3628001 atoms) budget

end Ideal.G622
