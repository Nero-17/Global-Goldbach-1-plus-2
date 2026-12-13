import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G619 and Blocks.VerifiedGroups.V619. -/
namespace Ideal.G619

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨750000000000000000,780000000000000000,53,3628001⟩
def heads : Array DesignQuote := #[
  ⟨1,4,619264655600347153,206631069932692763,7705086451994224416247610⟩,
  ⟨1,5,1199741841571108326,327301445418320426,7157420993396595719994717⟩,
  ⟨2,5,1544177625673816203,370146207950296091,7025225882700616379519880⟩,
  ⟨2,6,2813953087161613199,581556638260369050,6610935848287323982138919⟩,
  ⟨2,7,4538214464272398742,853268360140366619,6278087444570661714157635⟩,
  ⟨2,8,6792896575752749314,1190319577469732140,6031509226730271678109604⟩,
  ⟨2,9,9654688307206387611,1596398810152865415,5854324244757309572758417⟩,
  ⟨2,10,13073749011769204647,2068014136088124125,5701091962224692703657924⟩,
  ⟨2,11,17151356605558440622,2609782243370356039,5582840901354367646584287⟩,
  ⟨2,12,21871918852361134445,3220428004931205989,5483496827501216845600594⟩,
  ⟨2,13,27212772257713380850,3898847013443584798,5394953607485956630705955⟩,
  ⟨2,14,33226991411046043549,4646913232373752168,5319388218475855751553147⟩,
  ⟨3,13,45530255340168806462,5683346422493685764,5214636244807555599595036⟩,
  ⟨3,14,56109036176033249427,6852309631063491576,5120874300646347981246330⟩,
  ⟨4,14,99483528643964053608,10546832710672097218,5056818608662136908927670⟩,
  ⟨5,14,174109425964103558463,16202209840751575832,5026351455924229268721278⟩,
  ⟨6,14,301282435015081338652,24787845155685874458,5012755514832857480326968⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9679694934,196807931⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8682743596,160796695⟩,
  ⟨35,66,16,.progression 13,8397065055,151227867⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 13,7637223316,127213357⟩,
  ⟨70,72,16,.progression 12,7201623116,114286047⟩,
  ⟨72,75,16,.progression 11,7004121388,108546671⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,16,.progression 10,6468488185,93701504⟩,
  ⟨79,80,16,.progression 10,6155907592,85484931⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 9,5736366725,75076418⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 9,5260530967,64005199⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73400911494 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 8,10005707196,116711115⟩,
  ⟨85,86,15,.progression 8,9448187863,105018360⟩,
  ⟨86,87,15,.progression 8,4514248488,48325860⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7906978606,75747944⟩,
  ⟨90,91,15,.progression 7,3721988531,33953610⟩,
  ⟨91,92,15,.progression 6,3667633800,33055355⟩,
  ⟨92,93,15,.progression 6,6799292838,57544080⟩,
  ⟨93,94,15,.progression 6,3248250846,26492877⟩,
  ⟨94,95,15,.progression 5,3129257650,24750788⟩,
  ⟨95,96,15,.progression 5,6002227516,45837377⟩,
  ⟨96,97,15,.progression 5,5668673567,41285554⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10471663827,71581580⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75264415228 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 4,2419963476,15540965⟩,
  ⟨129,130,15,.progression 4,6773459070,41112166⟩,
  ⟨130,131,15,.progression 4,6452710611,37681441⟩,
  ⟨131,132,15,.progression 4,2037464556,11408779⟩,
  ⟨132,133,15,.progression 4,3935868529,21472959⟩,
  ⟨133,134,15,.progression 3,5639496453,29676265⟩,
  ⟨134,135,15,.progression 3,3631713754,18575004⟩,
  ⟨135,136,14,.progression 3,1747941688,8671118⟩,
  ⟨136,137,14,.progression 3,6571101134,31086036⟩,
  ⟨137,138,14,.progression 3,1549133527,7016042⟩,
  ⟨138,139,14,.progression 2,4468961331,19611516⟩,
  ⟨139,140,14,.progression 2,4280128182,18129611⟩,
  ⟨140,141,14,.progression 2,4071054911,16565451⟩,
  ⟨141,142,14,.progression 1,3894529573,15304184⟩,
  ⟨142,143,14,.progression 1,3703391646,13980094⟩,
  ⟨143,144,14,.progression 1,4712428686,17154112⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66212332870 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5600610978,19624536⟩,
  ⟨145,146,14,.progression 1,3180805626,10707393⟩,
  ⟨146,147,14,.progression 1,3069055423,10074922⟩,
  ⟨147,148,14,.progression 0,2927952943,9271868⟩,
  ⟨148,149,14,.progression 0,2786368160,8480857⟩,
  ⟨149,150,14,.progression 0,4456853285,13136487⟩,
  ⟨150,151,14,.progression 0,5090341594,14451546⟩,
  ⟨151,152,14,.progression 0,4024246753,10992424⟩,
  ⟨152,153,14,.progression 0,3861994394,10246549⟩,
  ⟨153,154,14,.progression 0,2942190185,7551029⟩,
  ⟨154,155,14,.progression 20,4200174528,10417527⟩,
  ⟨155,156,14,.progression 20,2690945715,6462821⟩,
  ⟨156,157,14,.progression 20,4460905613,10266821⟩,
  ⟨157,158,14,.progression 20,3050363780,6790333⟩,
  ⟨158,159,14,.progression 20,3513437960,7586505⟩,
  ⟨159,160,13,.progression 20,3343803903,6969181⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59363081639 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,13,.progression 20,3717248341,7502978⟩,
  ⟨161,162,13,.progression 20,4552044089,8908899⟩,
  ⟨162,163,13,.progression 20,3850688462,7316202⟩,
  ⟨163,192,13,.progression 20,2763218029,5120935⟩,
  ⟨192,193,13,.progression 20,3507411085,6334104⟩,
  ⟨193,194,13,.progression 20,3351423029,5920002⟩,
  ⟨194,195,13,.progression 20,3627643626,6297330⟩,
  ⟨195,196,13,.progression 20,2290008417,3888593⟩,
  ⟨196,197,13,.progression 19,5081436384,8365554⟩,
  ⟨197,198,13,.progression 19,3113632820,4974535⟩,
  ⟨198,199,13,.progression 19,4298147771,6685593⟩,
  ⟨199,200,13,.progression 19,3140980077,4749101⟩,
  ⟨200,201,13,.progression 19,3008697192,4449733⟩,
  ⟨201,202,13,.progression 19,3154873263,4561384⟩,
  ⟨202,256,13,.progression 19,3015104018,4275179⟩,
  ⟨256,257,13,.progression 19,3926046028,5468570⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56493421323 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2759218118,3787942⟩,
  ⟨258,260,13,.progression 19,3577735873,4840035⟩,
  ⟨260,261,13,.progression 19,3870143456,5177626⟩,
  ⟨261,262,13,.progression 19,2827776951,3750962⟩,
  ⟨262,264,13,.progression 19,2904533152,3828401⟩,
  ⟨264,265,13,.progression 19,4566124813,5997134⟩,
  ⟨265,266,13,.progression 18,2838143126,3657464⟩,
  ⟨266,267,13,.progression 18,3254099246,4122863⟩,
  ⟨267,269,13,.progression 18,2588588383,3230649⟩,
  ⟨269,270,13,.progression 18,3475192594,4287399⟩,
  ⟨270,271,13,.progression 18,3470561713,4236018⟩,
  ⟨271,273,13,.progression 18,3327701725,4032452⟩,
  ⟨273,274,13,.progression 18,3463812272,4174153⟩,
  ⟨274,275,13,.progression 18,3174276472,3814550⟩,
  ⟨275,277,13,.progression 18,3172804963,3811362⟩,
  ⟨277,278,13,.progression 18,3158632127,3802286⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 52495896280 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,12,.progression 18,3143955107,3802600⟩,
  ⟨279,281,12,.progression 18,3461723797,4221072⟩,
  ⟨281,282,11,.progression 18,2873538548,3540377⟩,
  ⟨282,283,11,.progression 18,3376457211,4217168⟩,
  ⟨283,284,11,.progression 18,3130775785,3969834⟩,
  ⟨284,286,11,.progression 18,3193423262,4117651⟩,
  ⟨286,287,10,.progression 18,3508414020,4619570⟩,
  ⟨287,288,10,.progression 18,2995848717,4036910⟩,
  ⟨288,290,10,.progression 18,3373016142,4653950⟩,
  ⟨290,291,10,.progression 18,2663464027,3769302⟩,
  ⟨291,320,10,.progression 18,3550916823,5165398⟩,
  ⟨320,322,9,.progression 18,2948608741,4421520⟩,
  ⟨322,323,9,.progression 18,2964975157,4581861⟩,
  ⟨323,325,9,.progression 18,3509031399,5603515⟩,
  ⟨325,326,9,.progression 18,3410789563,5646395⟩,
  ⟨326,327,8,.progression 18,3201388942,5488367⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 51378182731 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,8,.progression 18,3003215024,5339495⟩,
  ⟨328,330,8,.progression 18,3042488987,5614339⟩,
  ⟨330,331,8,.progression 18,3068684057,5889923⟩,
  ⟨331,332,8,.progression 18,2984047873,5962371⟩,
  ⟨332,334,8,.progression 18,3398072465,7063891⟩,
  ⟨334,335,7,.progression 18,3156877478,6835978⟩,
  ⟨335,336,7,.progression 18,3062501053,6919501⟩,
  ⟨336,340,7,.progression 18,2969517625,7007174⟩,
  ⟨340,341,7,.progression 18,3377536068,8316188⟩,
  ⟨341,345,7,.progression 18,3230557565,8309442⟩,
  ⟨345,349,7,.progression 18,2899903453,7800415⟩,
  ⟨349,352,7,.progression 18,3137998892,8814899⟩,
  ⟨352,384,7,.progression 18,3178463377,9326810⟩,
  ⟨384,389,6,.progression 18,2903650747,8930332⟩,
  ⟨389,394,6,.progression 18,3193059625,10262473⟩,
  ⟨394,398,6,.progression 18,3230837583,10890358⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 49960695461 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,6,.progression 18,3235675926,11420968⟩,
  ⟨402,407,6,.progression 17,3177079300,11730874⟩,
  ⟨407,411,6,.progression 17,2939275742,11324161⟩,
  ⟨411,418,5,.progression 17,3140029073,12657341⟩,
  ⟨418,452,5,.progression 17,2981766812,12566510⟩,
  ⟨452,458,5,.progression 17,3290156773,14526279⟩,
  ⟨458,463,5,.geometry,2969132830,12701118⟩,
  ⟨463,470,5,.geometry,3032624103,12304368⟩,
  ⟨470,475,5,.geometry,3407150215,13092281⟩,
  ⟨475,482,5,.geometry,3066996543,11167438⟩,
  ⟨482,516,5,.geometry,3120610490,10758154⟩,
  ⟨516,522,5,.geometry,3043744372,9946729⟩,
  ⟨522,528,5,.geometry,3070183240,9505161⟩,
  ⟨528,533,5,.geometry,3380556147,9898921⟩,
  ⟨533,540,4,.geometry,2968885368,8240691⟩,
  ⟨540,546,4,.geometry,3036398702,7994001⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 50040100631 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3177702138,7928465⟩,
  ⟨581,589,4,.geometry,3178949695,7515787⟩,
  ⟨589,596,4,.geometry,3108859354,6961415⟩,
  ⟨596,604,4,.geometry,3228422368,6845878⟩,
  ⟨604,611,4,.geometry,3179338540,6389388⟩,
  ⟨611,647,4,.geometry,3056210726,5809225⟩,
  ⟨647,654,4,.geometry,3118415719,5611755⟩,
  ⟨654,662,4,.geometry,3076427499,5241247⟩,
  ⟨662,674,3,.geometry,3271752542,5276159⟩,
  ⟨674,716,3,.geometry,3149881997,4812920⟩,
  ⟨716,728,3,.geometry,3228451235,4672717⟩,
  ⟨728,769,3,.geometry,3172414323,4351471⟩,
  ⟨769,782,3,.geometry,3131015986,4065468⟩,
  ⟨782,795,3,.geometry,3269357207,4019672⟩,
  ⟨795,837,3,.geometry,3173036194,3694348⟩,
  ⟨837,852,3,.geometry,3191526702,3516240⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 50798474380 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,3,.geometry,3203126480,3337281⟩,
  ⟨866,910,3,.geometry,3196229586,3149189⟩,
  ⟨910,924,2,.geometry,3183275867,2973712⟩,
  ⟨924,968,2,.geometry,3286818217,2911182⟩,
  ⟨968,981,2,.geometry,3223685576,2705113⟩,
  ⟨981,1024,2,.geometry,3270770960,2599816⟩,
  ⟨1024,1037,2,.geometry,3166611227,2385515⟩,
  ⟨1037,1051,2,.geometry,3329216806,2373951⟩,
  ⟨1051,1097,1,.geometry,3194343906,2157316⟩,
  ⟨1097,1155,1,.geometry,3176028792,2032413⟩,
  ⟨1155,1182,1,.geometry,3287562862,1991313⟩,
  ⟨1182,1238,1,.geometry,3261315632,1870515⟩,
  ⟨1238,1291,1,.geometry,3288979330,1786393⟩,
  ⟨1291,1345,1,.geometry,3238422902,1664255⟩,
  ⟨1345,1372,1,.geometry,3344911025,1626085⟩,
  ⟨1372,1377,1,.geometry,3278372387,1506353⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 51966741957 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3266679897,1420208⟩,
  ⟨1410,1415,1,.geometry,3355888941,1377970⟩,
  ⟨1415,1420,1,.geometry,3282980793,1274204⟩,
  ⟨1420,1425,0,.geometry,3378969617,1240083⟩,
  ⟨1425,1429,0,.geometry,3303229960,1148693⟩,
  ⟨1429,1433,0,.geometry,3298272274,1086190⟩,
  ⟨1433,1439,0,.geometry,3409691402,1063160⟩,
  ⟨1439,1443,0,.geometry,3423733527,1010627⟩,
  ⟨1443,1476,0,.geometry,3383904171,944890⟩,
  ⟨1476,1480,0,.geometry,3378206681,892455⟩,
  ⟨1480,1485,0,.geometry,3346059520,835777⟩,
  ⟨1485,1490,0,.geometry,3378040897,798286⟩,
  ⟨1490,1495,0,.geometry,3450563800,770330⟩,
  ⟨1495,1499,0,.geometry,3459638906,729781⟩,
  ⟨1499,1539,0,.geometry,3402641704,677777⟩,
  ⟨1539,1544,0,.geometry,3484883627,655668⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 54019311816 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,0,.geometry,3501513108,621674⟩,
  ⟨1549,1554,0,.geometry,3515274846,588856⟩,
  ⟨1554,1600,20,.geometry,3492352037,553362⟩,
  ⟨1600,1605,20,.geometry,3549551614,532645⟩,
  ⟨1605,1610,20,.geometry,3519665752,500062⟩,
  ⟨1610,1615,20,.geometry,3523342634,473563⟩,
  ⟨1615,1666,20,.geometry,3560303029,452751⟩,
  ⟨1666,1671,20,.geometry,3582215443,430838⟩,
  ⟨1671,1676,20,.geometry,3558591522,404612⟩,
  ⟨1676,1729,20,.geometry,3617023215,388755⟩,
  ⟨1729,1734,20,.geometry,3608289514,366428⟩,
  ⟨1734,1739,20,.geometry,3635495640,348671⟩,
  ⟨1739,1794,20,.geometry,2966227346,269962⟩,
  ⟨1794,1795,20,.off,674010726,0⟩,
  ⟨1795,1800,20,.off,3653050349,0⟩,
  ⟨1800,1856,20,.off,3679759481,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 53642598435 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3676493596,0⟩,
  ⟨1861,1920,20,.off,3757111990,0⟩,
  ⟨1920,1925,20,.off,3797554654,0⟩,
  ⟨1925,1985,20,.off,3752790168,0⟩,
  ⟨1985,1991,20,.off,3831774558,0⟩,
  ⟨1991,2051,20,.off,3836508727,0⟩,
  ⟨2051,2058,20,.off,3903043719,0⟩,
  ⟨2058,2122,20,.off,3956261404,0⟩,
  ⟨2122,2180,20,.off,3922672067,0⟩,
  ⟨2180,2184,20,.off,4017692775,0⟩,
  ⟨2184,2244,20,.off,4050141470,0⟩,
  ⟨2244,2306,20,.off,4091573530,0⟩,
  ⟨2306,2369,20,.off,4187779028,0⟩,
  ⟨2369,2433,19,.off,4190300163,0⟩,
  ⟨2433,2497,19,.off,4214931747,0⟩,
  ⟨2497,2561,19,.off,4241345972,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 63427975568 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4260450556,0⟩,
  ⟨2625,2689,19,.off,4315422261,0⟩,
  ⟨2689,2754,19,.off,4353062613,0⟩,
  ⟨2754,2819,19,.off,4389607334,0⟩,
  ⟨2819,2884,19,.off,4433066713,0⟩,
  ⟨2884,3009,19,.off,4440608001,0⟩,
  ⟨3009,3076,19,.off,4506258968,0⟩,
  ⟨3076,3203,19,.off,4581434850,0⟩,
  ⟨3203,3328,19,.off,4610159043,0⟩,
  ⟨3328,3529,19,.off,4301865775,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 3628001 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 3628001 44191936114 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141476748098 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75264415228) (y := 66212332870) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 214877659592 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73400911494) (y := 141476748098) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 115856502962 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59363081639) (y := 56493421323) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 103874079011 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 52495896280) (y := 51378182731) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 219730581973 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 115856502962) (y := 103874079011) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 434608241565 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 214877659592) (y := 219730581973) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 100000796092 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 49960695461) (y := 50040100631) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 102765216337 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 50798474380) (y := 51966741957) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 202766012429 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 100000796092) (y := 102765216337) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 107661910251 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 54019311816) (y := 53642598435) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_3628001 (atoms : Atoms) : Ideal.Paid params 1023986 3628001 107619911682 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 3628001)
    (x := 63427975568) (y := 44191936114) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_3628001 (atoms : Atoms) : Ideal.Paid params 225653 3628001 215281821933 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 3628001)
    (x := 107661910251) (y := 107619911682) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_3628001 atoms)

private theorem M9948_3628001 (atoms : Atoms) : Ideal.Paid params 9948 3628001 418047834362 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 3628001)
    (x := 202766012429) (y := 215281821933) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_3628001 atoms)

private theorem M53_3628001 (atoms : Atoms) : Ideal.Paid params 53 3628001 852656075927 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 3628001)
    (x := 434608241565) (y := 418047834362) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_3628001 atoms)

private theorem budget : ticks 146758549868 ≤ params.sharpMainLo - ticks 852656075927 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 146758549868 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 852656075927) (amount := 146758549868)
    valid logRange (M53_3628001 atoms) budget

end Ideal.G619
