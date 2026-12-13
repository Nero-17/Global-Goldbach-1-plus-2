import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G632 and Blocks.VerifiedGroups.V632. -/
namespace Ideal.G632

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1216652902400000000,1265319018496000000,53,4256715⟩
def heads : Array DesignQuote := #[
  ⟨1,4,486209643380951391,162234385298530922,7705086447812677240441769⟩,
  ⟨1,5,941965681700047996,256977563064733363,7157420989512266358155467⟩,
  ⟨2,5,1212396102760272913,290616713822171533,7025225878888029248638084⟩,
  ⟨2,6,2209348005274067851,456603567678296428,6610935844699571878632713⟩,
  ⟨2,7,3563135119880942084,669935397165341025,6278087441163546299312158⟩,
  ⟨2,8,5333376933096173917,934567899312103614,6031509223456974158345481⟩,
  ⟨2,9,7580284979693140044,1253397079833245695,5854324241580170268165584⟩,
  ⟨2,10,10264727356796743302,1623681289876758569,5701091959130712494327507⟩,
  ⟨2,11,13466221438428023572,2049045277431541706,5582840898324562238237495⟩,
  ⟨2,12,17172525129759981504,2528487888817369265,5483496824525325424337772⟩,
  ⟨2,13,21365844405986614157,3061142009307071371,5394953604558117577693426⟩,
  ⟨2,14,26087850265746393497,3648478963184646446,5319388215589026003364456⟩,
  ⟨3,13,35747638818273493383,4462224454396949706,5214636241977574703444780⟩,
  ⟨3,14,44053466055350972983,5380024607300844711,5120874297867251652744746⟩,
  ⟨4,14,78108528707060673991,8280743656893807389,5056818605917803577516344⟩,
  ⟨5,14,136700329272198505859,12721008291968658944,5026351453196430448282645⟩,
  ⟨6,14,236548985844556394338,19461936789166288278,5012755512112437171398525⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9671147707,194444534⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8674135953,158400786⟩,
  ⟨35,66,16,.progression 13,8388438184,148821756⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 13,7628544010,124778939⟩,
  ⟨70,72,16,.progression 13,7192911882,111995058⟩,
  ⟨72,75,16,.progression 13,6995394282,106475029⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,16,.progression 12,6459717166,92116499⟩,
  ⟨79,80,16,.progression 11,6147109125,84041230⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,16,.progression 10,5728607859,73753067⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,16,.progression 10,5254088667,62858738⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73297780471 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,16,.progression 9,9994250948,114635397⟩,
  ⟨85,86,15,.progression 9,9437476058,103149903⟩,
  ⟨86,87,15,.progression 8,4508876313,47429508⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7896139014,74325687⟩,
  ⟨90,91,15,.progression 7,3716547340,33237072⟩,
  ⟨91,92,15,.progression 7,3662187076,32344357⟩,
  ⟨92,93,15,.progression 7,6788345603,56348427⟩,
  ⟨93,94,15,.progression 6,3242760936,25939676⟩,
  ⟨94,95,15,.progression 6,3123754308,24221968⟩,
  ⟨95,96,15,.progression 6,5991190721,44889052⟩,
  ⟨96,97,15,.progression 5,5657596186,40463869⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10449394716,69921634⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75135425769 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 5,2414367987,15150531⟩,
  ⟨129,130,15,.progression 5,6756598515,40162160⟩,
  ⟨130,131,15,.progression 4,6435798099,36788374⟩,
  ⟨131,132,15,.progression 4,2031807712,11109069⟩,
  ⟨132,133,15,.progression 4,3924529796,20870932⟩,
  ⟨133,134,15,.progression 4,5622439103,28844494⟩,
  ⟨134,135,15,.progression 4,3620317316,18083032⟩,
  ⟨135,136,15,.progression 4,1742458933,8457078⟩,
  ⟨136,137,15,.progression 3,6551761336,30271008⟩,
  ⟨137,138,15,.progression 3,1544876156,6810799⟩,
  ⟨138,139,15,.progression 3,4457291245,19060857⟩,
  ⟨139,140,15,.progression 3,4269625497,17669195⟩,
  ⟨140,141,14,.progression 2,4060617564,16183042⟩,
  ⟨141,142,14,.progression 2,3884061353,14922155⟩,
  ⟨142,143,14,.progression 2,3692888426,13621579⟩,
  ⟨143,144,14,.progression 2,4698381007,16702372⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66022526722 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5582992836,19065029⟩,
  ⟨145,146,14,.progression 1,3170196573,10369330⟩,
  ⟨146,147,14,.progression 1,3058421311,9735314⟩,
  ⟨147,148,14,.progression 1,2917286006,8967272⟩,
  ⟨148,149,14,.progression 1,2775666616,8234462⟩,
  ⟨149,150,14,.progression 0,4438969465,12787745⟩,
  ⟨150,151,14,.progression 0,5068811964,14030361⟩,
  ⟨151,152,14,.progression 0,4006244000,10639040⟩,
  ⟨152,153,14,.progression 0,3843943574,9891290⟩,
  ⟨153,154,14,.progression 0,2927703844,7265039⟩,
  ⟨154,155,14,.progression 0,4178375580,10007426⟩,
  ⟨155,156,14,.progression 0,2676375826,6236114⟩,
  ⟨156,157,14,.progression 0,4435319528,9971474⟩,
  ⟨157,158,14,.progression 20,3032036791,6586113⟩,
  ⟨158,159,14,.progression 20,3491387764,7340107⟩,
  ⟨159,160,14,.progression 20,3321808620,6721174⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59083387588 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,14,.progression 20,3693939487,7211823⟩,
  ⟨161,162,14,.progression 20,4524986630,8532203⟩,
  ⟨162,163,14,.progression 20,3829145427,6979232⟩,
  ⟨163,192,14,.progression 20,2748663108,4866782⟩,
  ⟨192,193,13,.progression 20,3489424265,5993113⟩,
  ⟨193,194,13,.progression 20,3333380955,5577048⟩,
  ⟨194,195,13,.progression 20,3607293546,5909633⟩,
  ⟨195,196,13,.progression 20,2276391878,3628357⟩,
  ⟨196,197,13,.progression 20,5049557242,7865297⟩,
  ⟨197,198,13,.progression 20,3093073217,4723269⟩,
  ⟨198,199,13,.progression 19,4268360471,6361110⟩,
  ⟨199,200,13,.progression 19,3117988284,4497825⟩,
  ⟨200,201,13,.progression 19,2985639374,4197049⟩,
  ⟨201,202,13,.progression 19,3129428773,4281705⟩,
  ⟨202,256,13,.progression 19,2989582772,3993863⟩,
  ⟨256,257,13,.progression 19,3891137549,5082679⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56117693966 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2733546247,3503413⟩,
  ⟨258,260,13,.progression 19,3542611724,4449542⟩,
  ⟨260,261,13,.progression 19,3830213025,4732441⟩,
  ⟨261,262,13,.progression 19,2797149727,3408559⟩,
  ⟨262,264,13,.progression 19,2871446547,3457452⟩,
  ⟨264,265,13,.progression 19,4511609626,5384333⟩,
  ⟨265,266,13,.progression 19,2802476513,3320873⟩,
  ⟨266,267,13,.progression 19,3211170118,3789137⟩,
  ⟨267,269,13,.progression 18,2552703913,2972162⟩,
  ⟨269,270,13,.progression 18,3424814621,3923529⟩,
  ⟨270,271,13,.progression 18,3417617230,3852435⟩,
  ⟨271,273,13,.progression 18,3274609462,3646766⟩,
  ⟨273,274,13,.progression 18,3405712784,3750833⟩,
  ⟨274,275,13,.progression 18,3118432019,3406509⟩,
  ⟨275,277,13,.progression 18,3114365396,3383202⟩,
  ⟨277,278,13,.progression 18,3097573453,3353665⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 51766387256 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,13,.progression 18,3081295720,3333400⟩,
  ⟨279,281,13,.progression 18,3392376897,3676470⟩,
  ⟨281,282,13,.progression 18,2817817908,3065852⟩,
  ⟨282,283,13,.progression 18,3314001744,3629783⟩,
  ⟨283,284,13,.progression 18,3075636236,3397723⟩,
  ⟨284,286,12,.progression 18,3138341989,3505418⟩,
  ⟨286,287,11,.progression 18,3449944128,3910533⟩,
  ⟨287,288,11,.progression 18,2945506580,3398916⟩,
  ⟨288,290,11,.progression 18,3315875001,3899378⟩,
  ⟨290,291,11,.progression 18,2617962444,3143484⟩,
  ⟨291,320,10,.progression 18,3489588730,4288353⟩,
  ⟨320,322,10,.progression 18,2896529259,3654675⟩,
  ⟨322,323,10,.progression 18,2912386931,3772553⟩,
  ⟨323,325,10,.progression 18,3446508914,4596173⟩,
  ⟨325,326,10,.progression 18,3349711263,4613930⟩,
  ⟨326,327,10,.progression 18,3144307666,4470109⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 50448148160 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,9,.progression 18,2949798079,4335686⟩,
  ⟨328,330,9,.progression 18,2988365580,4546066⟩,
  ⟨330,331,9,.progression 18,3014085595,4756388⟩,
  ⟨331,332,9,.progression 18,2930945586,4802924⟩,
  ⟨332,334,8,.progression 18,3336181707,5677606⟩,
  ⟨334,335,8,.progression 18,3097362989,5483067⟩,
  ⟨335,336,8,.progression 18,3005041085,5539427⟩,
  ⟨336,340,8,.progression 18,2914083598,5599662⟩,
  ⟨340,341,8,.progression 18,3314808812,6635263⟩,
  ⟨341,345,8,.progression 18,3170888478,6620132⟩,
  ⟨345,349,7,.progression 18,2845027808,6206101⟩,
  ⟨349,352,7,.progression 18,3075811793,7004812⟩,
  ⟨352,384,7,.progression 18,3112506555,7403457⟩,
  ⟨384,389,7,.progression 18,2841237348,7081181⟩,
  ⟨389,394,7,.progression 18,3125110977,8130260⟩,
  ⟨394,398,7,.progression 18,3162865709,8620174⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 48982563905 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,7,.progression 18,3168390422,9033268⟩,
  ⟨402,407,7,.progression 18,3111833060,9289042⟩,
  ⟨407,411,6,.progression 18,2877771522,8981179⟩,
  ⟨411,418,6,.progression 17,3072371068,10047226⟩,
  ⟨418,452,6,.progression 17,2918617002,9965196⟩,
  ⟨452,458,6,.progression 17,3221792303,11508411⟩,
  ⟨458,463,6,.progression 17,2908669660,10868066⟩,
  ⟨463,470,6,.progression 17,2972160909,11610582⟩,
  ⟨470,475,5,.geometry,3337945882,13246023⟩,
  ⟨475,482,5,.geometry,3001714163,11298576⟩,
  ⟨482,516,5,.geometry,3050984205,10884486⟩,
  ⟨516,522,5,.geometry,2972664526,10063533⟩,
  ⟨522,528,5,.geometry,2995139710,9616779⟩,
  ⟨528,533,5,.geometry,3293993519,10015164⟩,
  ⟨533,540,5,.geometry,2894100102,8337461⟩,
  ⟨540,546,5,.geometry,2961935765,8087874⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 48922936684 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,5,.geometry,3102006512,8021568⟩,
  ⟨581,589,5,.geometry,3105547211,7604044⟩,
  ⟨589,596,4,.geometry,3038442339,7043162⟩,
  ⟨596,604,4,.geometry,3151832660,6926269⟩,
  ⟨604,611,4,.geometry,3100430662,6464418⟩,
  ⟨611,647,4,.geometry,2976763493,5877442⟩,
  ⟨647,654,4,.geometry,3033621708,5677654⟩,
  ⟨654,662,4,.geometry,2988972012,5302794⟩,
  ⟨662,674,4,.geometry,3178067318,5338116⟩,
  ⟨674,716,4,.geometry,3062960968,4869437⟩,
  ⟨716,728,4,.geometry,3142862435,4727588⟩,
  ⟨728,769,4,.geometry,3091845723,4402570⟩,
  ⟨769,782,4,.geometry,3055190077,4113208⟩,
  ⟨782,795,3,.geometry,3188073320,4066875⟩,
  ⟨795,837,3,.geometry,3090491254,3737731⟩,
  ⟨837,852,3,.geometry,3104646253,3557531⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 49499484352 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,3,.geometry,3111884433,3376470⟩,
  ⟨866,910,3,.geometry,3101014313,3186169⟩,
  ⟨910,924,3,.geometry,3092903373,3008632⟩,
  ⟨924,968,3,.geometry,3198288119,2945368⟩,
  ⟨968,981,3,.geometry,3141794154,2736879⟩,
  ⟨981,1024,3,.geometry,3192899627,2630345⟩,
  ⟨1024,1037,2,.geometry,3093794479,2413528⟩,
  ⟨1037,1051,2,.geometry,3249013262,2401828⟩,
  ⟨1051,1097,2,.geometry,3114516821,2182650⟩,
  ⟨1097,1155,2,.geometry,3095646942,2056279⟩,
  ⟨1155,1182,2,.geometry,3203248814,2014697⟩,
  ⟨1182,1238,2,.geometry,3176540735,1892480⟩,
  ⟨1238,1291,2,.geometry,3202302244,1807370⟩,
  ⟨1291,1345,1,.geometry,3150365088,1683799⟩,
  ⟨1345,1372,1,.geometry,3249753255,1645180⟩,
  ⟨1372,1377,1,.geometry,3180786293,1524041⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 50592257667 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3165083010,1436885⟩,
  ⟨1410,1415,1,.geometry,3246748000,1394151⟩,
  ⟨1415,1420,1,.geometry,3171471398,1289166⟩,
  ⟨1420,1425,1,.geometry,3263351565,1254645⟩,
  ⟨1425,1429,1,.geometry,3195930866,1162182⟩,
  ⟨1429,1433,1,.geometry,3197122965,1098945⟩,
  ⟨1433,1439,1,.geometry,3311561542,1075645⟩,
  ⟨1439,1443,1,.geometry,3331904259,1022494⟩,
  ⟨1443,1476,0,.geometry,3292298239,955985⟩,
  ⟨1476,1480,0,.geometry,3282532200,902935⟩,
  ⟨1480,1485,0,.geometry,3246924033,845591⟩,
  ⟨1485,1490,0,.geometry,3273455594,807660⟩,
  ⟨1490,1495,0,.geometry,3338863490,779376⟩,
  ⟨1495,1499,0,.geometry,3342629984,738351⟩,
  ⟨1499,1539,0,.geometry,3282427437,685736⟩,
  ⟨1539,1544,0,.geometry,3356382111,663368⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 52314799808 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,0,.geometry,3366749094,628974⟩,
  ⟨1549,1554,0,.geometry,3374142633,595770⟩,
  ⟨1554,1600,0,.geometry,3357483226,559860⟩,
  ⟨1600,1605,0,.geometry,3421518383,538899⟩,
  ⟨1605,1610,0,.geometry,3402037131,505934⟩,
  ⟨1610,1615,0,.geometry,3415393489,479124⟩,
  ⟨1615,1666,20,.geometry,3460182783,458068⟩,
  ⟨1666,1671,20,.geometry,3476844130,435897⟩,
  ⟨1671,1676,20,.geometry,3449124177,409363⟩,
  ⟨1676,1729,20,.geometry,3500728530,393320⟩,
  ⟨1729,1734,20,.geometry,3487061670,370731⟩,
  ⟨1734,1739,20,.geometry,3507901154,352765⟩,
  ⟨1739,1795,20,.geometry,3507362261,333577⟩,
  ⟨1795,1800,20,.geometry,3513319238,315876⟩,
  ⟨1800,1856,20,.geometry,3532884695,300130⟩,
  ⟨1856,1861,20,.geometry,3523483125,282869⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1075185 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1075185 55303176876 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1861,1862,20,.geometry,440438677,34212⟩,
  ⟨1862,1920,20,.off,3153289883,0⟩,
  ⟨1920,1925,20,.off,3625851499,0⟩,
  ⟨1925,1985,20,.off,3576093851,0⟩,
  ⟨1985,1991,20,.off,3643960936,0⟩,
  ⟨1991,2051,20,.off,3640823888,0⟩,
  ⟨2051,2058,20,.off,3695995335,0⟩,
  ⟨2058,2122,20,.off,3738082516,0⟩,
  ⟨2122,2180,20,.off,3697928787,0⟩,
  ⟨2180,2184,20,.off,3778656975,0⟩,
  ⟨2184,2244,20,.off,3800050659,0⟩,
  ⟨2244,2306,20,.off,3829501691,0⟩,
  ⟨2306,2369,20,.off,3909715926,0⟩,
  ⟨2369,2433,20,.off,3915310750,0⟩,
  ⟨2433,2497,20,.off,3956490326,0⟩,
  ⟨2497,2561,20,.off,4000155315,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1075185 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1075185 2235223 56402381226 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,20,.off,4037708448,0⟩,
  ⟨2625,2689,20,.off,4110281278,0⟩,
  ⟨2689,2754,19,.off,4144276158,0⟩,
  ⟨2754,2819,19,.off,4170471780,0⟩,
  ⟨2819,2884,19,.off,4202818386,0⟩,
  ⟨2884,3009,19,.off,4200796202,0⟩,
  ⟨3009,3076,19,.off,4253344784,0⟩,
  ⟨3076,3203,19,.off,4314356482,0⟩,
  ⟨3203,3328,19,.off,4331118106,0⟩,
  ⟨3328,3396,19,.off,4350390255,0⟩,
  ⟨3396,3530,19,.off,4419871048,0⟩,
  ⟨3530,3531,19,.off,4439118891,0⟩,
  ⟨3531,3532,19,.off,4521755301,0⟩,
  ⟨3532,3533,19,.off,915874818,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4256715 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 4256715 56412181937 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141157952491 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75135425769) (y := 66022526722) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 214455732962 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73297780471) (y := 141157952491) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 115201081554 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59083387588) (y := 56117693966) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 102214535416 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 51766387256) (y := 50448148160) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 217415616970 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 115201081554) (y := 102214535416) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 431871349932 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 214455732962) (y := 217415616970) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 97905500589 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 48982563905) (y := 48922936684) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 100091742019 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 49499484352) (y := 50592257667) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 197997242608 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 97905500589) (y := 100091742019) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1075185 (atoms : Atoms) : Ideal.Paid params 225653 1075185 107617976684 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1075185)
    (x := 52314799808) (y := 55303176876) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1075185_4256715 (atoms : Atoms) : Ideal.Paid params 1075185 4256715 112814563163 [] :=
  Ideal.Paid.append (o := params) (a := 1075185) (b := 2235223) (c := 4256715)
    (x := 56402381226) (y := 56412181937) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_4256715 (atoms : Atoms) : Ideal.Paid params 225653 4256715 220432539847 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1075185) (c := 4256715)
    (x := 107617976684) (y := 112814563163) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1075185 atoms) (M1075185_4256715 atoms)

private theorem M9948_4256715 (atoms : Atoms) : Ideal.Paid params 9948 4256715 418429782455 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 4256715)
    (x := 197997242608) (y := 220432539847) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_4256715 atoms)

private theorem M53_4256715 (atoms : Atoms) : Ideal.Paid params 53 4256715 850301132387 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 4256715)
    (x := 431871349932) (y := 418429782455) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_4256715 atoms)

private theorem budget : ticks 149239263074 ≤ params.sharpMainLo - ticks 850301132387 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 149239263074 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 850301132387) (amount := 149239263074)
    valid logRange (M53_4256715 atoms) budget

end Ideal.G632
