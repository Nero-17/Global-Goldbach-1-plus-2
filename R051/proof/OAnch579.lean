import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G579 and Blocks.VerifiedGroups.V579. -/
namespace Ideal.G579

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨161143162880000000,168878034698240000,47,1931873⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1306940176391661207,436088863736063239,7537584594637844414845878⟩,
  ⟨1,5,2532020506022994105,690760181797150039,7001824905313095669673009⟩,
  ⟨2,5,3258942242841929229,781182807086255015,6872503600993328731183006⟩,
  ⟨2,6,5938766642330542197,1227358371902827590,6467219870491201986450944⟩,
  ⟨2,7,9577770450239955852,1800798058862847754,6141607300686074516324330⟩,
  ⟨2,8,14336211917323951040,2512134850730101946,5900389478180535210601906⟩,
  ⟨2,9,20375940731054469606,3369153261491288859,5727056343135059092558545⟩,
  ⟨2,10,27591769672937814663,4364483691104865503,5577155196741028686259674⟩,
  ⟨2,11,36197442866329123881,5507869525529980105,5461474810768843843283710⟩,
  ⟨2,12,46160053370257711545,6796619646172806315,5364290390411007856310164⟩,
  ⟨2,13,57431770558600323756,8228403233488495514,5277672022751561520653777⟩,
  ⟨3,13,96090288688688129382,11994537338508727651,5101274602224415512011498⟩,
  ⟨4,13,167964591237242485609,18172793998099724606,5045704628749963667414431⟩,
  ⟨5,13,288532290863913545031,27380734751970518912,5020090154751619026478662⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨26,27,13,.progression 11,10952405510,254696431⟩,
  ⟨27,28,14,.geometry,0,0⟩,
  ⟨28,29,14,.geometry,0,0⟩,
  ⟨29,31,13,.progression 10,9693535142,203712016⟩,
  ⟨31,32,14,.geometry,0,0⟩,
  ⟨32,33,14,.geometry,0,0⟩,
  ⟨33,35,13,.progression 10,8695153582,166623598⟩,
  ⟨35,66,13,.progression 10,8409066268,156769860⟩,
  ⟨66,67,14,.geometry,0,0⟩,
  ⟨67,70,13,.progression 9,7648137902,131680373⟩,
  ⟨70,72,13,.progression 8,7211915661,118170801⟩,
  ⟨72,75,13,.progression 8,7014132568,112282301⟩,
  ⟨75,76,14,.geometry,0,0⟩,
  ⟨76,79,13,.progression 8,6477736709,97077244⟩,
  ⟨79,80,13,.progression 7,6164711926,88611347⟩,
  ⟨80,81,14,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 89 47 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 47 89 73596419239 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨81,82,13,.progression 7,5745656460,77865666⟩,
  ⟨82,83,14,.geometry,0,0⟩,
  ⟨83,84,13,.progression 6,5270513320,66606535⟩,
  ⟨84,85,13,.progression 6,10026430332,121556261⟩,
  ⟨85,86,13,.progression 6,9469736808,109577477⟩,
  ⟨86,87,13,.progression 5,4525336710,50463883⟩,
  ⟨87,88,14,.geometry,0,0⟩,
  ⟨88,89,14,.geometry,0,0⟩,
  ⟨89,90,13,.progression 5,7930858506,79277057⟩,
  ⟨90,91,13,.progression 5,3734285691,35585646⟩,
  ⟨91,92,13,.progression 5,3680016465,34664249⟩,
  ⟨92,93,13,.progression 4,6824898856,60509562⟩,
  ⟨93,94,12,.progression 4,3261034905,27864940⟩,
  ⟨94,95,12,.progression 4,3141590907,26066635⟩,
  ⟨95,96,12,.progression 4,6025923740,48412230⟩,
  ⟨96,97,12,.progression 4,5691107740,43790928⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 182 89 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 89 182 76109631509 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨97,98,14,.geometry,0,0⟩,
  ⟨98,99,12,.progression 3,10513261677,76008666⟩,
  ⟨99,128,14,.geometry,0,0⟩,
  ⟨128,129,12,.progression 3,2429616217,16507585⟩,
  ⟨129,130,12,.progression 3,6800584980,43860749⟩,
  ⟨130,131,12,.progression 2,6478630008,40235706⟩,
  ⟨131,132,12,.progression 2,2045678178,12149471⟩,
  ⟨132,133,12,.progression 2,3951774069,22824861⟩,
  ⟨133,134,12,.progression 2,5662364090,31543632⟩,
  ⟨134,135,12,.progression 1,3646479825,19752193⟩,
  ⟨135,136,12,.progression 1,1755300658,9223847⟩,
  ⟨136,137,12,.progression 1,6601655466,33087957⟩,
  ⟨137,138,12,.progression 1,1557023687,7472744⟩,
  ⟨138,139,12,.progression 1,4493116070,20970542⟩,
  ⟨139,140,12,.progression 0,4304799425,19484211⟩,
  ⟨140,141,12,.progression 0,4096303165,17807164⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 388 182 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 182 388 64707516843 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨141,142,12,.progression 0,3920270008,16457683⟩,
  ⟨142,143,12,.progression 0,3729670310,15066072⟩,
  ⟨143,144,12,.progression 0,4748108802,18526633⟩,
  ⟨144,145,12,.progression 0,5646045935,21248318⟩,
  ⟨145,146,12,.progression 0,3208590078,11628037⟩,
  ⟨146,147,12,.progression 0,3097170071,10963979⟩,
  ⟨147,148,11,.progression 17,2954956993,10094691⟩,
  ⟨148,149,11,.progression 17,2812148189,9242270⟩,
  ⟨149,150,11,.progression 17,4498203853,14328136⟩,
  ⟨150,151,11,.progression 17,5137736442,15780004⟩,
  ⟨151,152,11,.progression 17,4061865263,12018384⟩,
  ⟨152,153,11,.progression 17,3898215238,11215072⟩,
  ⟨153,154,11,.progression 17,2969898293,8276210⟩,
  ⟨154,155,11,.progression 17,4239904690,11458931⟩,
  ⟨155,156,11,.progression 17,2716495015,7172096⟩,
  ⟨156,157,11,.progression 17,4503487538,11541523⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 835 388 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 388 835 62347784757 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨157,158,11,.progression 17,3079614471,7718864⟩,
  ⟨158,159,11,.progression 17,3547281047,8719979⟩,
  ⟨159,160,11,.progression 17,3376323211,8124561⟩,
  ⟨160,161,11,.progression 16,3756070431,8827774⟩,
  ⟨161,162,11,.progression 16,4603060675,10484909⟩,
  ⟨162,163,11,.progression 16,3896995579,8613178⟩,
  ⟨163,192,11,.progression 16,2798566943,6030590⟩,
  ⟨192,193,11,.progression 16,3555429430,7462009⟩,
  ⟨193,194,11,.progression 16,3400232372,6976733⟩,
  ⟨194,195,11,.progression 16,3683285505,7423884⟩,
  ⟨195,196,11,.progression 16,2327769412,4586542⟩,
  ⟨196,197,11,.progression 16,5170924223,10002675⟩,
  ⟨197,198,11,.progression 16,3171977564,6043140⟩,
  ⟨198,199,11,.progression 16,4383502679,8250125⟩,
  ⟨199,200,11,.progression 16,3207545844,5969968⟩,
  ⟨200,201,11,.progression 16,3076001041,5684528⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1811 835 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 835 1811 57155499886 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨201,202,11,.progression 16,3229783539,5935998⟩,
  ⟨202,256,11,.progression 15,3090818698,5619511⟩,
  ⟨256,257,11,.progression 15,4030378006,7192902⟩,
  ⟨257,258,11,.progression 15,2836440953,4985520⟩,
  ⟨258,260,11,.progression 15,3684158085,6375272⟩,
  ⟨260,261,11,.progression 15,3991893935,6825153⟩,
  ⟨261,262,11,.progression 15,2921708127,4948350⟩,
  ⟨262,264,10,.progression 15,3005754514,5054703⟩,
  ⟨264,265,10,.progression 15,4726247120,7924405⟩,
  ⟨265,266,10,.progression 15,2938380923,4923726⟩,
  ⟨266,267,10,.progression 15,3369842832,5657849⟩,
  ⟨267,269,10,.progression 15,2681357558,4522526⟩,
  ⟨269,270,10,.progression 15,3600623006,6111624⟩,
  ⟨270,271,10,.progression 15,3596888890,6165233⟩,
  ⟨271,273,10,.progression 15,3449771689,5977175⟩,
  ⟨273,274,9,.progression 15,3590627113,6314107⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3942 1811 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1811 3942 54839209042 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨274,275,9,.progression 15,3288861976,5881810⟩,
  ⟨275,277,9,.progression 15,3285698936,5984710⟩,
  ⟨277,278,9,.progression 15,3269224608,6083652⟩,
  ⟨278,279,8,.progression 15,3253143296,6192398⟩,
  ⟨279,281,8,.progression 15,3579788141,6999108⟩,
  ⟨281,282,8,.progression 15,2972082573,5963934⟩,
  ⟨282,283,8,.progression 15,3493580821,7220731⟩,
  ⟨283,284,8,.progression 15,3240603611,6898289⟩,
  ⟨284,286,8,.progression 15,3306727777,7254316⟩,
  ⟨286,287,7,.progression 15,3635943089,8255438⟩,
  ⟨287,288,7,.progression 15,3105172693,7311081⟩,
  ⟨288,290,7,.progression 15,3496579227,8529022⟩,
  ⟨290,291,7,.progression 15,2761427877,6985131⟩,
  ⟨291,320,7,.progression 15,3682083153,9674725⟩,
  ⟨320,322,7,.progression 15,3059498844,8366315⟩,
  ⟨322,323,7,.progression 15,3079385271,8746932⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 8595 3942 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3942 8595 52626149485 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨323,325,7,.progression 15,3648194357,10789919⟩,
  ⟨325,326,6,.progression 15,3549483608,10964253⟩,
  ⟨326,327,6,.progression 15,3331587152,10734796⟩,
  ⟨327,328,6,.progression 15,3127549979,10513024⟩,
  ⟨328,330,6,.progression 15,3170767602,11121591⟩,
  ⟨330,331,6,.progression 15,3200594794,11735085⟩,
  ⟨331,332,6,.progression 15,3114894657,11942501⟩,
  ⟨332,334,5,.progression 15,3549194265,14215404⟩,
  ⟨334,335,5,.progression 15,3296230218,13816580⟩,
  ⟨335,336,5,.progression 15,3199110967,14041422⟩,
  ⟨336,340,5,.progression 15,3103438282,14271773⟩,
  ⟨340,341,5,.progression 15,3531539537,16993094⟩,
  ⟨341,345,5,.progression 14,3379571664,17004008⟩,
  ⟨345,349,5,.progression 14,3035300613,15968314⟩,
  ⟨349,352,5,.progression 14,3286292508,18051191⟩,
  ⟨352,384,5,.progression 14,3330553520,19105620⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 18749 8595 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 8595 18749 53075572298 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨384,389,5,.progression 14,3045425463,18299371⟩,
  ⟨389,394,5,.geometry,3355106356,19715712⟩,
  ⟨394,398,4,.geometry,3396924632,18885568⟩,
  ⟨398,402,4,.geometry,3402421624,17935212⟩,
  ⟨402,407,4,.geometry,3341234654,16680343⟩,
  ⟨407,411,4,.geometry,3091540683,14650849⟩,
  ⟨411,418,4,.geometry,3304485102,14823340⟩,
  ⟨418,452,4,.geometry,3142813791,13372027⟩,
  ⟨452,458,4,.geometry,3473715903,13984604⟩,
  ⟨458,463,4,.geometry,3140261358,11963536⟩,
  ⟨463,470,4,.geometry,3213172478,11589826⟩,
  ⟨470,475,4,.geometry,3616911742,12331983⟩,
  ⟨475,482,3,.geometry,3259224082,10518920⟩,
  ⟨482,516,3,.geometry,3314814160,10133404⟩,
  ⟨516,522,3,.geometry,3231797455,9369100⟩,
  ⟨522,528,3,.geometry,3258428673,8953175⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 40917 18749 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 18749 40917 52811485126 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨528,533,3,.geometry,3586141114,9324069⟩,
  ⟨533,540,3,.geometry,3153118198,7762136⟩,
  ⟨540,546,3,.geometry,3229492815,7529772⟩,
  ⟨546,581,3,.geometry,3384942281,7468041⟩,
  ⟨581,589,3,.geometry,3391644516,7079329⟩,
  ⟨589,596,3,.geometry,3322367042,6557150⟩,
  ⟨596,604,2,.geometry,3447203843,6448323⟩,
  ⟨604,611,2,.geometry,3390912564,6018342⟩,
  ⟨611,647,2,.geometry,3255587541,5471870⟩,
  ⟨647,654,2,.geometry,3317700719,5285868⟩,
  ⟨654,662,2,.geometry,3268801010,4936876⟩,
  ⟨662,674,2,.geometry,3475525740,4969761⟩,
  ⟨674,716,1,.geometry,3348821240,4533423⟩,
  ⟨716,728,1,.geometry,3433064638,4401362⟩,
  ⟨728,769,1,.geometry,3374199287,4098772⟩,
  ⟨769,782,1,.geometry,3330927295,3829377⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 89305 40917 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 40917 89305 53806164314 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨782,795,1,.geometry,3478923260,3786241⟩,
  ⟨795,837,1,.geometry,3377256921,3479810⟩,
  ⟨837,852,1,.geometry,3397816017,3312045⟩,
  ⟨852,866,1,.geometry,3411092570,3143478⟩,
  ⟨866,910,1,.geometry,3404708309,2966309⟩,
  ⟨910,924,1,.geometry,3401543148,2801022⟩,
  ⟨924,968,1,.geometry,3523597259,2742123⟩,
  ⟨968,981,0,.geometry,3464570374,2548021⟩,
  ⟨981,1024,0,.geometry,3515544452,2448839⟩,
  ⟨1024,1037,0,.geometry,3403961807,2246983⟩,
  ⟨1037,1051,0,.geometry,3579174813,2236091⟩,
  ⟨1051,1097,0,.geometry,3435397687,2032037⟩,
  ⟨1097,1155,0,.geometry,3419127444,1914386⟩,
  ⟨1155,1182,0,.geometry,3542951523,1875674⟩,
  ⟨1182,1238,0,.geometry,3518499461,1761890⟩,
  ⟨1238,1291,0,.geometry,3552342678,1682654⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 194929 89305 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 89305 194929 55467485326 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1291,1345,0,.geometry,3501878212,1567609⟩,
  ⟨1345,1372,0,.geometry,3621471956,1531655⟩,
  ⟨1372,1377,0,.geometry,3554001361,1418876⟩,
  ⟨1377,1410,0,.geometry,3545938651,1337734⟩,
  ⟨1410,1415,0,.geometry,3647825292,1297949⟩,
  ⟨1415,1420,0,.geometry,3573598212,1200209⟩,
  ⟨1420,1425,17,.geometry,3677595656,1168069⟩,
  ⟨1425,1429,17,.geometry,3596719103,1081987⟩,
  ⟨1429,1433,17,.geometry,3592953237,1023113⟩,
  ⟨1433,1439,17,.geometry,3716086109,1001421⟩,
  ⟨1439,1443,17,.geometry,3733227499,951938⟩,
  ⟨1443,1476,17,.geometry,3691707621,890019⟩,
  ⟨1476,1480,17,.geometry,3687462434,840630⟩,
  ⟨1480,1485,17,.geometry,3654416922,787243⟩,
  ⟨1485,1490,17,.geometry,3691456020,751929⟩,
  ⟨1490,1495,17,.geometry,3772995426,725596⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 425493 194929 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 194929 425493 58276909688 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1495,1499,17,.geometry,3785279882,687403⟩,
  ⟨1499,1539,17,.geometry,3725340241,638418⟩,
  ⟨1539,1544,17,.geometry,3817927298,617594⟩,
  ⟨1544,1549,17,.geometry,3838824132,585574⟩,
  ⟨1549,1554,17,.geometry,3856685648,554661⟩,
  ⟨1554,1557,17,.geometry,1383899976,190928⟩,
  ⟨1557,1600,17,.off,2462713065,0⟩,
  ⟨1600,1605,17,.off,3931099699,0⟩,
  ⟨1605,1610,17,.off,3919285693,0⟩,
  ⟨1610,1615,17,.off,3945761339,0⟩,
  ⟨1615,1666,17,.off,4010492041,0⟩,
  ⟨1666,1671,17,.off,4059598765,0⟩,
  ⟨1671,1676,17,.off,4058072579,0⟩,
  ⟨1676,1729,17,.off,4151210910,0⟩,
  ⟨1729,1734,17,.off,4168662516,0⟩,
  ⟨1734,1739,17,.off,4228826434,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 884559 425493 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 425493 884559 59346954796 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1739,1795,17,.off,4264677131,0⟩,
  ⟨1795,1800,16,.off,4297890197,0⟩,
  ⟨1800,1856,16,.off,4329895021,0⟩,
  ⟨1856,1861,16,.off,4326654291,0⟩,
  ⟨1861,1920,16,.off,4422174970,0⟩,
  ⟨1920,1925,16,.off,4470461170,0⟩,
  ⟨1925,1985,16,.off,4418464536,0⟩,
  ⟨1985,1991,16,.off,4512206223,0⟩,
  ⟨1991,2051,16,.off,4518561752,0⟩,
  ⟨2051,2058,16,.off,4597749685,0⟩,
  ⟨2058,2122,16,.off,4661309312,0⟩,
  ⟨2122,2180,16,.off,4622625723,0⟩,
  ⟨2180,2184,16,.off,4735550415,0⟩,
  ⟨2184,2244,16,.off,4774786802,0⟩,
  ⟨2244,2306,16,.off,4824666299,0⟩,
  ⟨2306,2369,16,.off,4939200973,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1930871 884559 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 884559 1930871 72716874500 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2369,3525,16,.off,54530774,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 1931873 1930871 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 1930871 1931873 54530774 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M89_388 (atoms : Atoms) : Ideal.Paid params 89 388 140817148352 [] :=
  Ideal.Paid.append (o := params) (a := 89) (b := 182) (c := 388)
    (x := 76109631509) (y := 64707516843) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M47_388 (atoms : Atoms) : Ideal.Paid params 47 388 214413567591 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 89) (c := 388)
    (x := 73596419239) (y := 140817148352) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M89_388 atoms)

private theorem M388_1811 (atoms : Atoms) : Ideal.Paid params 388 1811 119503284643 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 835) (c := 1811)
    (x := 62347784757) (y := 57155499886) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1811_8595 (atoms : Atoms) : Ideal.Paid params 1811 8595 107465358527 [] :=
  Ideal.Paid.append (o := params) (a := 1811) (b := 3942) (c := 8595)
    (x := 54839209042) (y := 52626149485) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M388_8595 (atoms : Atoms) : Ideal.Paid params 388 8595 226968643170 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 1811) (c := 8595)
    (x := 119503284643) (y := 107465358527) (xs := []) (ys := [])
    (by decide) (by decide) (M388_1811 atoms) (M1811_8595 atoms)

private theorem M47_8595 (atoms : Atoms) : Ideal.Paid params 47 8595 441382210761 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 388) (c := 8595)
    (x := 214413567591) (y := 226968643170) (xs := []) (ys := [])
    (by decide) (by decide) (M47_388 atoms) (M388_8595 atoms)

private theorem M8595_40917 (atoms : Atoms) : Ideal.Paid params 8595 40917 105887057424 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 18749) (c := 40917)
    (x := 53075572298) (y := 52811485126) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M40917_194929 (atoms : Atoms) : Ideal.Paid params 40917 194929 109273649640 [] :=
  Ideal.Paid.append (o := params) (a := 40917) (b := 89305) (c := 194929)
    (x := 53806164314) (y := 55467485326) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M8595_194929 (atoms : Atoms) : Ideal.Paid params 8595 194929 215160707064 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 40917) (c := 194929)
    (x := 105887057424) (y := 109273649640) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_40917 atoms) (M40917_194929 atoms)

private theorem M194929_884559 (atoms : Atoms) : Ideal.Paid params 194929 884559 117623864484 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 425493) (c := 884559)
    (x := 58276909688) (y := 59346954796) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M884559_1931873 (atoms : Atoms) : Ideal.Paid params 884559 1931873 72771405274 [] :=
  Ideal.Paid.append (o := params) (a := 884559) (b := 1930871) (c := 1931873)
    (x := 72716874500) (y := 54530774) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M194929_1931873 (atoms : Atoms) : Ideal.Paid params 194929 1931873 190395269758 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 884559) (c := 1931873)
    (x := 117623864484) (y := 72771405274) (xs := []) (ys := [])
    (by decide) (by decide) (M194929_884559 atoms) (M884559_1931873 atoms)

private theorem M8595_1931873 (atoms : Atoms) : Ideal.Paid params 8595 1931873 405555976822 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 194929) (c := 1931873)
    (x := 215160707064) (y := 190395269758) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_194929 atoms) (M194929_1931873 atoms)

private theorem M47_1931873 (atoms : Atoms) : Ideal.Paid params 47 1931873 846938187583 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 8595) (c := 1931873)
    (x := 441382210761) (y := 405555976822) (xs := []) (ys := [])
    (by decide) (by decide) (M47_8595 atoms) (M8595_1931873 atoms)

private theorem budget : ticks 152491060202 ≤ params.sharpMainLo - ticks 846938187583 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 152491060202 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 846938187583) (amount := 152491060202)
    valid logRange (M47_1931873 atoms) budget

end Ideal.G579
