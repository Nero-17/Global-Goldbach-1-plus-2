import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G648 and Blocks.VerifiedGroups.V648. -/
namespace Ideal.G648

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2100000000000000000,2150400000000000000,59,5632742⟩
def heads : Array DesignQuote := #[
  ⟨1,4,377337901186164309,125906971025695286,7856166570519230110473869⟩,
  ⟨1,5,731041349023751101,199435320246737809,7297762574085265225170580⟩,
  ⟨2,5,940917170827479246,225542015026343918,7162975402532239218373234⟩,
  ⟨2,6,1714632264339163075,354361204377928809,6740562034540166643499409⟩,
  ⟨2,7,2765280264688967403,519923914309354893,6401187191879869019241806⟩,
  ⟨2,8,4139130701953147157,725300084835341387,6149774107278526678640913⟩,
  ⟨2,9,5882912583392241963,972737250021710250,5969114910156375981450454⟩,
  ⟨2,10,7966256394622990759,1260107669180583917,5812878073223088739526870⟩,
  ⟨2,11,10450874031531680440,1590224439172865313,5692308364222946466980837⟩,
  ⟨2,12,13327264639938125151,1962310583976014506,5591016367456016243482122⟩,
  ⟨2,13,16581618620117069121,2375693152608469639,5500737005963585592162815⟩,
  ⟨2,14,20246276027573541483,2831514011411659557,5423689942737476479561497⟩,
  ⟨3,13,27743051178612247402,3463046160381347887,5316884008909723605956822⟩,
  ⟨3,14,34189043051200717116,4175333121289232665,5221283595352323308675803⟩,
  ⟨3,15,41437930843953778575,4959742108400097949,5140336444228735665324893⟩,
  ⟨4,15,74326534935876509128,7735508892977137256,5068122549155377884389577⟩,
  ⟨5,15,132050643942346534369,12075721792392704360,5032922797477933755068758⟩,
  ⟨6,15,233049656509986461818,18847943199803342539,5016754315937379119359225⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8680434187,158368023⟩,
  ⟨35,66,17,.progression 14,8394506509,148749678⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7633999950,124607010⟩,
  ⟨70,72,17,.progression 14,7198016533,111769342⟩,
  ⟨72,75,17,.progression 14,7000339492,106225800⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 13,6464229862,91819444⟩,
  ⟨79,80,17,.progression 13,6151369202,83871433⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 12,5732529447,73752808⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 11,5257626104,62846338⟩,
  ⟨84,85,17,.progression 10,10000909304,114570884⟩,
  ⟨85,86,17,.progression 10,9444485865,103045558⟩,
  ⟨86,87,17,.progression 9,4512810672,47398625⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87698282070 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,16,.progression 8,7904858128,74191622⟩,
  ⟨90,91,16,.progression 8,3720600141,33175711⟩,
  ⟨91,92,16,.progression 8,3666167756,32284277⟩,
  ⟨92,93,16,.progression 7,6795595945,56163474⟩,
  ⟨93,94,16,.progression 7,3246185057,25815707⟩,
  ⟨94,95,16,.progression 7,3127020287,24110278⟩,
  ⟨95,96,16,.progression 7,5997381850,44691105⟩,
  ⟨96,97,16,.progression 6,5663343464,40265316⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10459735604,69641484⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2416689009,15074663⟩,
  ⟨129,130,16,.progression 5,6762911447,39821216⟩,
  ⟨130,131,16,.progression 5,6441681745,36457339⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66693862625 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2033616917,11023065⟩,
  ⟨132,133,16,.progression 5,3927961606,20727441⟩,
  ⟨133,134,16,.progression 4,5627231840,28601883⟩,
  ⟨134,135,16,.progression 4,3623340433,17896503⟩,
  ⟨135,136,16,.progression 4,1743879393,8351090⟩,
  ⟨136,137,16,.progression 4,6556879814,29917914⟩,
  ⟨137,138,16,.progression 4,1546030144,6747467⟩,
  ⟨138,139,16,.progression 3,4460513396,18884007⟩,
  ⟨139,140,16,.progression 3,4272593516,17462129⟩,
  ⟨140,141,16,.progression 3,4064532466,15961325⟩,
  ⟨141,142,16,.progression 3,3888862800,14753574⟩,
  ⟨142,143,16,.progression 3,3698652471,13508017⟩,
  ⟨143,144,15,.progression 2,4705933383,16567983⟩,
  ⟨144,145,15,.progression 2,5591770517,18885221⟩,
  ⟨145,146,15,.progression 2,3175052213,10259555⟩,
  ⟨146,147,15,.progression 1,3063020856,9623987⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62239042926 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2921561893,8839081⟩,
  ⟨148,149,15,.progression 1,2779617320,8090000⟩,
  ⟨149,150,15,.progression 1,4445123717,12537989⟩,
  ⟨150,151,15,.progression 1,5075603268,13802945⟩,
  ⟨151,152,15,.progression 1,4011401357,10507659⟩,
  ⟨152,153,15,.progression 0,3848726168,9769094⟩,
  ⟨153,154,15,.progression 0,2931188944,7152989⟩,
  ⟨154,155,15,.progression 0,4183109415,9819484⟩,
  ⟨155,156,15,.progression 0,2679278326,6100987⟩,
  ⟨156,157,15,.progression 0,4439821685,9713449⟩,
  ⟨157,158,15,.progression 0,3034935756,6436693⟩,
  ⟨158,159,15,.progression 0,3494523413,7205257⟩,
  ⟨159,160,15,.progression 21,3324547832,6632260⟩,
  ⟨160,161,15,.progression 21,3696709956,7094133⟩,
  ⟨161,162,15,.progression 21,4528021752,8364281⟩,
  ⟨162,163,15,.progression 21,3831388779,6816210⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59364442092 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2750054860,4736038⟩,
  ⟨192,193,15,.progression 21,3491720941,5807177⟩,
  ⟨193,194,15,.progression 21,3337375561,5381208⟩,
  ⟨194,195,15,.progression 21,3613344469,5680498⟩,
  ⟨195,196,14,.progression 21,2281462831,3467919⟩,
  ⟨196,197,14,.progression 21,5060361535,7475768⟩,
  ⟨197,198,14,.progression 21,3099417362,4464244⟩,
  ⟨198,199,14,.progression 21,4276739390,6025130⟩,
  ⟨199,200,14,.progression 21,3123781630,4301523⟩,
  ⟨200,201,14,.progression 21,2990909957,4048245⟩,
  ⟨201,202,14,.progression 20,3134613971,4116775⟩,
  ⟨202,256,14,.progression 20,2994213501,3821832⟩,
  ⟨256,257,14,.progression 20,3896714961,4838936⟩,
  ⟨257,258,14,.progression 20,2737158806,3318905⟩,
  ⟨258,260,14,.progression 20,3546799985,4189290⟩,
  ⟨260,261,14,.progression 20,3834220742,4429066⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54244993056 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2799685803,3170691⟩,
  ⟨262,264,14,.progression 20,2873611362,3195139⟩,
  ⟨264,265,14,.progression 20,4514336597,4944578⟩,
  ⟨265,266,14,.progression 20,2803689465,3028188⟩,
  ⟨266,267,14,.progression 20,3212010056,3431619⟩,
  ⟨267,269,14,.progression 20,2552902376,2703954⟩,
  ⟨269,270,14,.progression 20,3424484474,3606822⟩,
  ⟨270,271,14,.progression 20,3416574030,3584817⟩,
  ⟨271,273,14,.progression 19,3272978516,3375051⟩,
  ⟨273,274,14,.progression 19,3403246362,3447668⟩,
  ⟨274,275,14,.progression 19,3115466230,3110189⟩,
  ⟨275,277,14,.progression 19,3110689890,3068520⟩,
  ⟨277,278,14,.progression 19,3093132685,3020196⟩,
  ⟨278,279,14,.progression 19,3076089173,2981221⟩,
  ⟨279,281,14,.progression 19,3385682326,3263917⟩,
  ⟨281,282,14,.progression 19,2811498036,2703689⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50918713640 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3305567311,3178244⟩,
  ⟨283,284,14,.progression 19,3066888249,2955226⟩,
  ⟨284,286,13,.progression 19,3128658161,3029328⟩,
  ⟨286,287,13,.progression 19,3438665430,3356241⟩,
  ⟨287,288,13,.progression 19,2938122640,2897812⟩,
  ⟨288,290,13,.progression 19,3310056998,3304344⟩,
  ⟨290,291,13,.progression 19,2615425519,2648207⟩,
  ⟨291,320,12,.progression 19,3488189021,3591958⟩,
  ⟨320,322,12,.progression 19,2897396918,3043923⟩,
  ⟨322,323,11,.progression 19,2913390016,3126323⟩,
  ⟨323,325,11,.progression 19,3446839644,3789864⟩,
  ⟨325,326,11,.progression 19,3349112264,3785612⟩,
  ⟨326,327,11,.progression 19,3142900672,3651614⟩,
  ⟨327,328,10,.progression 19,2948217063,3527413⟩,
  ⟨328,330,10,.progression 19,2986225748,3684551⟩,
  ⟨330,331,10,.progression 19,3011340442,3840920⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 50040407676 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2927678437,3865310⟩,
  ⟨332,334,10,.progression 19,3333181614,4555280⟩,
  ⟨334,335,9,.progression 19,3095140348,4386626⟩,
  ⟨335,336,9,.progression 19,3002552549,4419919⟩,
  ⟨336,340,9,.progression 19,2911329988,4456919⟩,
  ⟨340,341,9,.progression 19,3311284008,5269515⟩,
  ⟨341,345,8,.progression 19,3166613947,5246626⟩,
  ⟨345,349,8,.progression 19,2839883459,4909013⟩,
  ⟨349,352,8,.progression 19,3070200169,5531370⟩,
  ⟨352,384,8,.progression 19,3106774600,5837036⟩,
  ⟨384,389,8,.progression 19,2835950144,5574472⟩,
  ⟨389,394,8,.progression 19,3119237418,6392227⟩,
  ⟨394,398,7,.progression 19,3155991305,6768966⟩,
  ⟨398,402,7,.progression 19,3158189576,7085584⟩,
  ⟨402,407,7,.progression 19,3098360841,7278835⟩,
  ⟨407,411,7,.progression 19,2864026314,7031417⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 49085003832 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3058034027,7864416⟩,
  ⟨418,452,7,.progression 19,2905317788,7812399⟩,
  ⟨452,458,7,.progression 19,3207495107,9035495⟩,
  ⟨458,463,7,.progression 18,2896119953,8534603⟩,
  ⟨463,470,6,.progression 18,2958862742,9107728⟩,
  ⟨470,475,6,.progression 18,3321932855,10704503⟩,
  ⟨475,482,6,.progression 18,2988114066,10075422⟩,
  ⟨482,516,6,.progression 18,3038018643,10725603⟩,
  ⟨516,522,6,.geometry,2960880554,10391408⟩,
  ⟨522,528,6,.geometry,2984163168,9930100⟩,
  ⟨528,533,5,.geometry,3281549796,10341464⟩,
  ⟨533,540,5,.geometry,2879930443,8609100⟩,
  ⟨540,546,5,.geometry,2944020881,8351381⟩,
  ⟨546,581,5,.geometry,3079478680,8282916⟩,
  ⟨581,589,5,.geometry,3079076740,7851789⟩,
  ⟨589,596,5,.geometry,3009538446,7272633⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 48737424849 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3123499428,7151930⟩,
  ⟨604,611,5,.geometry,3074218269,6675032⟩,
  ⟨611,647,5,.geometry,2953309960,6068933⟩,
  ⟨647,654,5,.geometry,3011498693,5862635⟩,
  ⟨654,662,5,.geometry,2968989298,5475562⟩,
  ⟨662,674,4,.geometry,3153710707,5512035⟩,
  ⟨674,716,4,.geometry,3035549758,5028086⟩,
  ⟨716,728,4,.geometry,3110530833,4881616⟩,
  ⟨728,769,4,.geometry,3055795648,4546008⟩,
  ⟨769,782,4,.geometry,3015139461,4247219⟩,
  ⟨782,795,4,.geometry,3147520313,4199376⟩,
  ⟨795,837,4,.geometry,3053944306,3859508⟩,
  ⟨837,852,4,.geometry,3070848981,3673437⟩,
  ⟨852,866,4,.geometry,3081072536,3486477⟩,
  ⟨866,910,4,.geometry,3073470577,3289976⟩,
  ⟨910,924,3,.geometry,3065078187,3106655⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 49071241440 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3165273607,3041329⟩,
  ⟨968,981,3,.geometry,3104988011,2826048⟩,
  ⟨981,1024,3,.geometry,3150879371,2716044⟩,
  ⟨1024,1037,3,.geometry,3051072285,2492162⟩,
  ⟨1037,1051,3,.geometry,3208339304,2480081⟩,
  ⟨1051,1097,3,.geometry,3079668499,2253761⟩,
  ⟨1097,1155,3,.geometry,3065293601,2123274⟩,
  ⟨1155,1182,3,.geometry,3176527015,2080337⟩,
  ⟨1182,1238,2,.geometry,3154719555,1954138⟩,
  ⟨1238,1291,2,.geometry,3176345078,1866255⟩,
  ⟨1291,1345,2,.geometry,3122206182,1738658⟩,
  ⟨1345,1372,2,.geometry,3219174086,1698781⟩,
  ⟨1372,1377,2,.geometry,3149278172,1573696⟩,
  ⟨1377,1410,2,.geometry,3132135255,1483700⟩,
  ⟨1410,1415,2,.geometry,3211200705,1439574⟩,
  ⟨1415,1420,1,.geometry,3134425227,1331168⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 50334624959 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,1,.geometry,3220523051,1295522⟩,
  ⟨1425,1429,1,.geometry,3149227263,1200047⟩,
  ⟨1429,1433,1,.geometry,3145432034,1134749⟩,
  ⟨1433,1439,1,.geometry,3252687174,1110690⟩,
  ⟨1439,1443,1,.geometry,3267121589,1055808⟩,
  ⟨1443,1476,1,.geometry,3230189100,987132⟩,
  ⟨1476,1480,1,.geometry,3225854457,932353⟩,
  ⟨1480,1485,1,.geometry,3196297366,873141⟩,
  ⟨1485,1490,1,.geometry,3228019047,833974⟩,
  ⟨1490,1495,1,.geometry,3298585556,804768⟩,
  ⟨1495,1499,0,.geometry,3304045850,762407⟩,
  ⟨1499,1539,0,.geometry,3239810433,708078⟩,
  ⟨1539,1544,0,.geometry,3307840399,684981⟩,
  ⟨1544,1549,0,.geometry,3312837677,649467⟩,
  ⟨1549,1554,0,.geometry,3314709147,615181⟩,
  ⟨1554,1600,0,.geometry,3292726219,578100⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 52000132760 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3349652294,556457⟩,
  ⟨1605,1610,0,.geometry,3324536949,522417⟩,
  ⟨1610,1615,0,.geometry,3331252719,494734⟩,
  ⟨1615,1666,0,.geometry,3369575565,472991⟩,
  ⟨1666,1671,0,.geometry,3393844387,450098⟩,
  ⟨1671,1676,0,.geometry,3375107548,422700⟩,
  ⟨1676,1729,0,.geometry,3434348526,406134⟩,
  ⟨1729,1734,0,.geometry,3430013140,382809⟩,
  ⟨1734,1739,0,.geometry,3460008473,364259⟩,
  ⟨1739,1795,21,.geometry,3457406668,344445⟩,
  ⟨1795,1800,21,.geometry,3457861542,326168⟩,
  ⟨1800,1856,21,.geometry,3471453499,309908⟩,
  ⟨1856,1861,21,.geometry,3456407456,292084⟩,
  ⟨1861,1920,21,.geometry,3519532137,281391⟩,
  ⟨1920,1925,21,.geometry,3544148489,267934⟩,
  ⟨1925,1985,21,.geometry,3488971801,249440⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 54870265162 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1989,21,.geometry,2657955678,180820⟩,
  ⟨1989,1991,21,.off,889639524,0⟩,
  ⟨1991,2051,21,.off,3538073222,0⟩,
  ⟨2051,2058,21,.off,3584214077,0⟩,
  ⟨2058,2122,21,.off,3617221495,0⟩,
  ⟨2122,2180,21,.off,3570438803,0⟩,
  ⟨2180,2184,21,.off,3640031024,0⟩,
  ⟨2184,2244,21,.off,3652006372,0⟩,
  ⟨2244,2306,21,.off,3671372992,0⟩,
  ⟨2306,2369,21,.off,3738929478,0⟩,
  ⟨2369,2433,21,.off,3734654675,0⟩,
  ⟨2433,2497,21,.off,3764010571,0⟩,
  ⟨2497,2561,21,.off,3795285865,0⟩,
  ⟨2561,2625,21,.off,3820335240,0⟩,
  ⟨2625,2689,21,.off,3877961214,0⟩,
  ⟨2689,2754,21,.off,3920431210,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 55472742260 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3962279143,0⟩,
  ⟨2819,2884,21,.off,4010794423,0⟩,
  ⟨2884,3009,21,.off,4027131943,0⟩,
  ⟨3009,3076,21,.off,4096574227,0⟩,
  ⟨3076,3203,20,.off,4161279445,0⟩,
  ⟨3203,3328,20,.off,4167724273,0⟩,
  ⟨3328,3396,20,.off,4176213739,0⟩,
  ⟨3396,3530,20,.off,4232495873,0⟩,
  ⟨3530,3531,20,.off,4240191345,0⟩,
  ⟨3531,3532,20,.off,4307897273,0⟩,
  ⟨3532,3534,20,.off,4311339041,0⟩,
  ⟨3534,3535,20,.off,4378540700,0⟩,
  ⟨3535,3536,20,.off,4407774846,0⟩,
  ⟨3536,3538,20,.off,4472726155,0⟩,
  ⟨3538,3539,20,.off,4509080640,0⟩,
  ⟨3539,3540,20,.off,4278970004,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5632742 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5632742 67741013070 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 128932905551 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66693862625) (y := 62239042926) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216631187621 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87698282070) (y := 128932905551) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113609435148 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59364442092) (y := 54244993056) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 100959121316 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 50918713640) (y := 50040407676) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 214568556464 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113609435148) (y := 100959121316) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 431199744085 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216631187621) (y := 214568556464) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 97822428681 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 49085003832) (y := 48737424849) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 99405866399 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 49071241440) (y := 50334624959) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 197228295080 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 97822428681) (y := 99405866399) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1244660 (atoms : Atoms) : Ideal.Paid params 261220 1244660 106870397922 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1244660)
    (x := 52000132760) (y := 54870265162) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1244660_5632742 (atoms : Atoms) : Ideal.Paid params 1244660 5632742 123213755330 [] :=
  Ideal.Paid.append (o := params) (a := 1244660) (b := 2587549) (c := 5632742)
    (x := 55472742260) (y := 67741013070) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_5632742 (atoms : Atoms) : Ideal.Paid params 261220 5632742 230084153252 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1244660) (c := 5632742)
    (x := 106870397922) (y := 123213755330) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1244660 atoms) (M1244660_5632742 atoms)

private theorem M11515_5632742 (atoms : Atoms) : Ideal.Paid params 11515 5632742 427312448332 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 5632742)
    (x := 197228295080) (y := 230084153252) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_5632742 atoms)

private theorem M59_5632742 (atoms : Atoms) : Ideal.Paid params 59 5632742 858512192417 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 5632742)
    (x := 431199744085) (y := 427312448332) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_5632742 atoms)

private theorem budget : ticks 140718606477 ≤ params.sharpMainLo - ticks 858512192417 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 140718606477 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 858512192417) (amount := 140718606477)
    valid logRange (M59_5632742 atoms) budget

end Ideal.G648
