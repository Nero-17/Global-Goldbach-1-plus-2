import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G599 and Blocks.VerifiedGroups.V599. -/
namespace Ideal.G599

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨356928000000000000,371205120000000000,53,2635123⟩
def heads : Array DesignQuote := #[
  ⟨1,4,897669837477303999,299526979305474898,7705086460743720696660232⟩,
  ⟨1,5,1739114370887993113,474447590579669556,7157421001524191529495657⟩,
  ⟨2,5,2238399457926954183,536554234582642042,7025225890678098282249035⟩,
  ⟨2,6,4079032720710880407,843009249334651054,6610935855794359623467212⟩,
  ⟨2,7,6578476873492919131,1236875434720590486,6278087451699731983078397⟩,
  ⟨2,8,9846805044379482686,1725456038938450847,6031509233579340520275851⟩,
  ⟨2,9,13995183437162423157,2314097843696485736,5854324251405176345307889⟩,
  ⟨2,10,18951364362053365659,2997739050304809622,5701091968698556848928468⟩,
  ⟨2,11,24862157637103567125,3783071888735883742,5582840907693952024367995⟩,
  ⟨2,12,31704961171088577011,4668247968236374247,5483496833727991249080352⟩,
  ⟨2,13,39446922562222132563,5651666368912125779,5394953613612185948935078⟩,
  ⟨2,14,48164977349841370589,6736043539052161002,5319388224516276935870847⟩,
  ⟨3,13,65999466351263874412,8238429907131666939,5214636250729025879249044⟩,
  ⟨3,14,81334190271926965967,9932928313863054280,5120874306461347063361677⟩,
  ⟨4,14,144208718567050023609,15288412067443718737,5056818614404397671720193⟩,
  ⟨5,14,252384464538460309391,23486298421890555290,5026351461631893114111779⟩,
  ⟨6,14,436731126756723706386,35931810184174674221,5012755520525082480644306⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9697579208,201753116⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 12,8700754285,165646400⟩,
  ⟨35,66,15,.progression 11,8414315188,155766979⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,15,.progression 10,7652399076,130747305⟩,
  ⟨70,72,15,.progression 10,7215609205,117279014⟩,
  ⟨72,75,15,.progression 10,7017567720,111463448⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,15,.progression 9,6480470449,96256462⟩,
  ⟨79,80,15,.progression 8,6167034999,87911254⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 8,5747427914,77146212⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 7,5271657116,65847141⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73574632491 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 7,10028035239,120083036⟩,
  ⟨85,86,15,.progression 7,9470601316,108150315⟩,
  ⟨86,87,15,.progression 7,4525489262,49806291⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 6,7929659438,78266789⟩,
  ⟨90,91,15,.progression 5,3733373717,35069625⟩,
  ⟨91,92,15,.progression 5,3679030561,34125194⟩,
  ⟨92,93,15,.progression 5,6822198903,59426961⟩,
  ⟨93,94,15,.progression 5,3259737969,27366084⟩,
  ⟨94,95,15,.progression 5,3140772880,25599689⟩,
  ⟨95,96,15,.progression 5,6025320978,47544308⟩,
  ⟨96,97,15,.progression 4,5691851949,42870589⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 4,10518259858,74302242⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75526943193 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,14,.progression 4,2430997306,16154659⟩,
  ⟨129,130,14,.progression 3,6803590526,42901744⟩,
  ⟨130,131,14,.progression 3,6480882750,39287488⟩,
  ⟨131,132,14,.progression 3,2046162038,11882456⟩,
  ⟨132,133,14,.progression 3,3952413298,22348237⟩,
  ⟨133,134,14,.progression 3,5662697200,30933784⟩,
  ⟨134,135,14,.progression 2,3646398118,19405179⟩,
  ⟨135,136,14,.progression 2,1755098716,9046948⟩,
  ⟨136,137,14,.progression 2,6599849443,32359743⟩,
  ⟨137,138,14,.progression 1,1556348976,7285460⟩,
  ⟨138,139,14,.progression 1,4490664757,20370988⟩,
  ⟨139,140,14,.progression 1,4301894516,18863762⟩,
  ⟨140,141,14,.progression 1,4092894084,17273141⟩,
  ⟨141,142,14,.progression 1,3916433344,15993356⟩,
  ⟨142,143,14,.progression 1,3725368651,14673785⟩,
  ⟨143,144,14,.progression 0,4741822142,18052576⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66540349171 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 0,5637475291,20605785⟩,
  ⟨145,146,14,.progression 0,3203004077,11212702⟩,
  ⟨146,147,14,.progression 0,3091306309,10530676⟩,
  ⟨147,148,14,.progression 0,2950272512,9704525⟩,
  ⟨148,149,14,.progression 0,2808760140,8916338⟩,
  ⟨149,150,14,.progression 0,4494273506,13866197⟩,
  ⟨150,151,14,.progression 0,5135390333,15332836⟩,
  ⟨151,152,14,.progression 20,4061915828,11637334⟩,
  ⟨152,153,13,.progression 20,3898781365,10812524⟩,
  ⟨153,154,13,.progression 20,2969737480,7935238⟩,
  ⟨154,155,13,.progression 20,4238773051,10920969⟩,
  ⟨155,156,13,.progression 20,2715282888,6800245⟩,
  ⟨156,157,13,.progression 20,4500321758,10861599⟩,
  ⟨157,158,13,.progression 20,3076778571,7217645⟩,
  ⟨158,159,13,.progression 20,3543254580,8102068⟩,
  ⟨159,160,13,.progression 20,3371574995,7488114⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59868847479 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,13,.progression 20,3749754761,8112192⟩,
  ⟨161,162,13,.progression 20,4593976694,9697098⟩,
  ⟨162,163,13,.progression 20,3888087356,8021281⟩,
  ⟨163,192,13,.progression 20,2791351195,5652728⟩,
  ⟨192,193,13,.progression 19,3545046825,6994186⟩,
  ⟨193,194,13,.progression 19,3389174381,6494246⟩,
  ⟨194,195,13,.progression 19,3670224266,6867941⟩,
  ⟨195,196,13,.progression 19,2318499752,4204353⟩,
  ⟨196,197,13,.progression 19,5148140509,9087828⟩,
  ⟨197,198,13,.progression 19,3156651868,5441793⟩,
  ⟨198,199,13,.progression 19,4360474912,7364542⟩,
  ⟨199,200,13,.progression 19,3189088255,5274873⟩,
  ⟨200,201,13,.progression 19,3056943521,4978452⟩,
  ⟨201,202,13,.progression 19,3208113480,5146585⟩,
  ⟨202,256,13,.progression 19,3068504838,4863806⟩,
  ⟨256,257,13,.progression 19,3999088759,6276010⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 57237599286 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2812934110,4383293⟩,
  ⟨258,260,13,.progression 19,3651229872,5657104⟩,
  ⟨260,261,13,.progression 18,3953694149,6046393⟩,
  ⟨261,262,13,.progression 18,2891861553,4342487⟩,
  ⟨262,264,13,.progression 18,2973763780,4391292⟩,
  ⟨264,265,13,.progression 18,4680192747,6818642⟩,
  ⟨265,266,13,.progression 18,2912772181,4191838⟩,
  ⟨266,267,13,.progression 18,3343924433,4767958⟩,
  ⟨267,269,13,.progression 18,2663673282,3771510⟩,
  ⟨269,270,12,.progression 18,3578893922,5048765⟩,
  ⟨270,271,11,.progression 18,3575984337,5038629⟩,
  ⟨271,273,11,.progression 18,3427547958,4839464⟩,
  ⟨273,274,11,.progression 18,3566237671,5059910⟩,
  ⟨274,275,11,.progression 18,3266761977,4668338⟩,
  ⟨275,277,11,.progression 18,3263861066,4707247⟩,
  ⟨277,278,10,.progression 18,3245608294,4740984⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 53887415186 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,10,.progression 18,3227747159,4784356⟩,
  ⟨279,281,10,.progression 18,3552634651,5360601⟩,
  ⟨281,282,10,.progression 18,2950163351,4533275⟩,
  ⟨282,283,10,.progression 18,3468639068,5446215⟩,
  ⟨283,284,9,.progression 18,3216197505,5166922⟩,
  ⟨284,286,9,.progression 18,3280038642,5398690⟩,
  ⟨286,287,9,.progression 18,3604799269,6103164⟩,
  ⟨287,288,9,.progression 18,3079857848,5371853⟩,
  ⟨288,290,8,.progression 18,3468398859,6232823⟩,
  ⟨290,291,8,.progression 18,2737961312,5078769⟩,
  ⟨291,320,8,.progression 18,3649070619,7000533⟩,
  ⟨320,322,8,.progression 18,3030529923,6026072⟩,
  ⟨322,323,8,.progression 18,3048717057,6275263⟩,
  ⟨323,325,8,.progression 18,3609907364,7711283⟩,
  ⟨325,326,7,.progression 18,3509091910,7806730⟩,
  ⟨326,327,7,.progression 18,3292552224,7618975⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 52822222285 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,7,.progression 18,3089813088,7439872⟩,
  ⟨328,330,7,.progression 18,3131357017,7849602⟩,
  ⟨330,331,7,.progression 18,3159557678,8261741⟩,
  ⟨331,332,7,.progression 18,3073678352,8388407⟩,
  ⟨332,334,7,.progression 18,3501594234,9964563⟩,
  ⟨334,335,7,.progression 18,3255264680,9666819⟩,
  ⟨335,336,6,.progression 18,3161024674,9807177⟩,
  ⟨336,340,6,.progression 18,3065845345,9952261⟩,
  ⟨340,341,6,.progression 18,3488016474,11833368⟩,
  ⟨341,345,6,.progression 18,3337163695,11844164⟩,
  ⟨345,349,6,.progression 18,2996489276,11136369⟩,
  ⟨349,352,6,.progression 18,3243484558,12602337⟩,
  ⟨352,384,5,.progression 18,3284272088,13351247⟩,
  ⟨384,389,5,.progression 17,2997659444,12781499⟩,
  ⟨389,394,5,.progression 17,3296770797,14670110⟩,
  ⟨394,398,5,.progression 17,3336155726,15549106⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 51593245768 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,5,.progression 17,3341536607,16289844⟩,
  ⟨402,407,5,.progression 17,3281424912,16747094⟩,
  ⟨407,411,5,.geometry,3036181517,15273769⟩,
  ⟨411,418,5,.geometry,3245289333,15453594⟩,
  ⟨418,452,5,.geometry,3086490746,13940574⟩,
  ⟨452,458,5,.geometry,3411433289,14579197⟩,
  ⟨458,463,4,.geometry,3083630713,12472198⟩,
  ⟨463,470,4,.geometry,3149253717,12082599⟩,
  ⟨470,475,4,.geometry,3537804515,12856311⟩,
  ⟨475,482,4,.geometry,3184257195,10966160⟩,
  ⟨482,516,4,.geometry,3239547089,10564253⟩,
  ⟨516,522,4,.geometry,3159382553,9767453⟩,
  ⟨522,528,4,.geometry,3186437547,9333844⟩,
  ⟨528,533,4,.geometry,3508107866,9720507⟩,
  ⟨533,540,4,.geometry,3085586275,8092164⟩,
  ⟨540,546,4,.geometry,3161460510,7849920⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 51893813865 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3314885349,7785565⟩,
  ⟨581,589,3,.geometry,3317299127,7380325⟩,
  ⟨589,596,3,.geometry,3242777690,6835945⟩,
  ⟨596,604,3,.geometry,3366001846,6722490⟩,
  ⟨604,611,3,.geometry,3313330745,6274228⟩,
  ⟨611,647,3,.geometry,3183471272,5704522⟩,
  ⟨647,654,3,.geometry,3246667829,5510611⟩,
  ⟨654,662,3,.geometry,3201324142,5146780⟩,
  ⟨662,674,3,.geometry,3406607802,5181063⟩,
  ⟨674,716,3,.geometry,3285990376,4726173⟩,
  ⟨716,728,2,.geometry,3372805359,4588497⟩,
  ⟨728,769,2,.geometry,3311612959,4273042⟩,
  ⟨769,782,2,.geometry,3265631362,3992193⟩,
  ⟨782,795,2,.geometry,3406944624,3947223⟩,
  ⟨795,837,2,.geometry,3303586543,3627763⟩,
  ⟨837,852,2,.geometry,3319694222,3452865⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 52943780532 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,2,.geometry,3328462342,3277131⟩,
  ⟨866,910,1,.geometry,3316422169,3092429⟩,
  ⟨910,924,1,.geometry,3305914169,2920115⟩,
  ⟨924,968,1,.geometry,3416596889,2858712⟩,
  ⟨968,981,1,.geometry,3354229033,2656357⟩,
  ⟨981,1024,1,.geometry,3406665534,2552958⟩,
  ⟨1024,1037,1,.geometry,3301603776,2342519⟩,
  ⟨1037,1051,1,.geometry,3474964793,2331164⟩,
  ⟨1051,1097,1,.geometry,3338745249,2118434⟩,
  ⟨1097,1155,1,.geometry,3326414694,1995781⟩,
  ⟨1155,1182,1,.geometry,3450684758,1955422⟩,
  ⟨1182,1238,1,.geometry,3430745291,1836801⟩,
  ⟨1238,1291,0,.geometry,3461082965,1754196⟩,
  ⟨1291,1345,0,.geometry,3404278853,1634260⟩,
  ⟨1345,1372,0,.geometry,3512360926,1596777⟩,
  ⟨1372,1377,0,.geometry,3438526583,1479203⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 54304100283 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,0,.geometry,3422266135,1394611⟩,
  ⟨1410,1415,0,.geometry,3511353352,1353134⟩,
  ⟨1415,1420,0,.geometry,3430727116,1251238⟩,
  ⟨1420,1425,0,.geometry,3530969276,1217732⟩,
  ⟨1425,1429,0,.geometry,3458882846,1127990⟩,
  ⟨1429,1433,0,.geometry,3461077393,1066613⟩,
  ⟨1433,1439,0,.geometry,3585937770,1043999⟩,
  ⟨1439,1443,0,.geometry,3608982097,992412⟩,
  ⟨1443,1476,0,.geometry,3575581015,927860⟩,
  ⟨1476,1480,0,.geometry,3578396586,876370⟩,
  ⟨1480,1485,0,.geometry,3553491257,820714⟩,
  ⟨1485,1490,20,.geometry,3581698706,783898⟩,
  ⟨1490,1495,20,.geometry,3651964038,756446⟩,
  ⟨1495,1499,20,.geometry,3654744976,716629⟩,
  ⟨1499,1539,20,.geometry,3587552442,665562⟩,
  ⟨1539,1544,20,.geometry,3666948493,643851⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 56876212557 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,20,.geometry,3676771938,610470⟩,
  ⟨1549,1554,20,.geometry,3683294853,578243⟩,
  ⟨1554,1600,20,.geometry,3663500841,543389⟩,
  ⟨1600,1605,20,.geometry,3731695373,523045⟩,
  ⟨1605,1610,20,.geometry,3708727439,491049⟩,
  ⟨1610,1615,20,.geometry,3721488909,465028⟩,
  ⟨1615,1666,20,.geometry,3769795280,444592⟩,
  ⟨1666,1670,20,.geometry,2809729771,314865⟩,
  ⟨1670,1671,20,.off,992264621,0⟩,
  ⟨1671,1676,20,.off,3787641702,0⟩,
  ⟨1676,1729,20,.off,3860358966,0⟩,
  ⟨1729,1734,20,.off,3861947439,0⟩,
  ⟨1734,1739,20,.off,3902475169,0⟩,
  ⟨1739,1795,20,.off,3919941861,0⟩,
  ⟨1795,1800,20,.off,3945424629,0⟩,
  ⟨1800,1856,20,.off,3987081235,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 57026110707 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3996653696,0⟩,
  ⟨1861,1920,20,.off,4098173600,0⟩,
  ⟨1920,1925,20,.off,4156827445,0⟩,
  ⟨1925,1985,20,.off,4122510683,0⟩,
  ⟨1985,1991,20,.off,4224756995,0⟩,
  ⟨1991,2051,20,.off,4245960952,0⟩,
  ⟨2051,2058,19,.off,4315197651,0⟩,
  ⟨2058,2122,19,.off,4359410212,0⟩,
  ⟨2122,2180,19,.off,4307588029,0⟩,
  ⟨2180,2184,19,.off,4396370801,0⟩,
  ⟨2184,2244,19,.off,4415838569,0⟩,
  ⟨2244,2306,19,.off,4444456491,0⟩,
  ⟨2306,2369,19,.off,4531698826,0⟩,
  ⟨2369,2433,19,.off,4532164686,0⟩,
  ⟨2433,2497,19,.off,4573635949,0⟩,
  ⟨2497,2561,19,.off,4617712286,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 69338956871 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4654477237,0⟩,
  ⟨2625,2689,19,.off,4731274892,0⟩,
  ⟨2689,2754,19,.off,4789928742,0⟩,
  ⟨2754,3527,19,.off,1801047830,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 2635123 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 2635123 15976728701 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 142067292364 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75526943193) (y := 66540349171) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 215641924855 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73574632491) (y := 142067292364) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 117106446765 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59868847479) (y := 57237599286) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 106709637471 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 53887415186) (y := 52822222285) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 223816084236 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 117106446765) (y := 106709637471) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 439458009091 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 215641924855) (y := 223816084236) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 103487059633 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 51593245768) (y := 51893813865) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 107247880815 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 52943780532) (y := 54304100283) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 210734940448 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 103487059633) (y := 107247880815) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 113902323264 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 56876212557) (y := 57026110707) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_2635123 (atoms : Atoms) : Ideal.Paid params 1023986 2635123 85315685572 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 2635123)
    (x := 69338956871) (y := 15976728701) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_2635123 (atoms : Atoms) : Ideal.Paid params 225653 2635123 199218008836 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 2635123)
    (x := 113902323264) (y := 85315685572) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_2635123 atoms)

private theorem M9948_2635123 (atoms : Atoms) : Ideal.Paid params 9948 2635123 409952949284 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 2635123)
    (x := 210734940448) (y := 199218008836) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_2635123 atoms)

private theorem M53_2635123 (atoms : Atoms) : Ideal.Paid params 53 2635123 849410958375 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 2635123)
    (x := 439458009091) (y := 409952949284) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_2635123 atoms)

private theorem budget : ticks 149740508860 ≤ params.sharpMainLo - ticks 849410958375 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 149740508860 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 849410958375) (amount := 149740508860)
    valid logRange (M53_2635123 atoms) budget

end Ideal.G599
