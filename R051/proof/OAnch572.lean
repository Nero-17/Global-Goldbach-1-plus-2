import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G572 and Blocks.VerifiedGroups.V572. -/
namespace Ideal.G572

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨120627167641600000,126417271688396800,47,1587383⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1510563886464182163,504032305416539103,7537584601037166970402132⟩,
  ⟨1,5,2926514005868883573,798381880102050783,7001824911257564416133353⟩,
  ⟨2,5,3766691487690629561,902892515608367290,6872503606828005178896061⟩,
  ⟨2,6,6864037495567534186,1418583048561607838,6467219875981797212197049⟩,
  ⟨2,7,11070004849274286560,2081365686392804926,6141607305900228418438869⟩,
  ⟨2,8,16569820335752544734,2903530050006218297,5900389483189897958072558⟩,
  ⟨2,9,23550550127589656579,3894073494889553710,5727056347997264003616870⟩,
  ⟨2,10,31890618651134900527,5044478223850941353,5577155201475969249544646⟩,
  ⟨2,11,41837071763466128870,6366005660182595636,5461474815405573090477599⟩,
  ⟨2,12,53351875568690041609,7855545404097246230,5364290394965228649312112⟩,
  ⟨2,13,66379747348262509622,9510403490106677839,5277672027232244316578666⟩,
  ⟨3,13,111061334150871488091,13863308169209176908,5101274606555338928423175⟩,
  ⟨4,13,194133785857550172527,21004148503699961581,5045704633033708816013406⟩,
  ⟨5,13,333486155608071410062,31646703249425738550,5020090159013617781501779⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨26,27,13,.progression 11,10958507661,257616903⟩,
  ⟨27,28,14,.geometry,0,0⟩,
  ⟨28,29,14,.geometry,0,0⟩,
  ⟨29,31,13,.progression 10,9699691756,205615055⟩,
  ⟨31,32,14,.geometry,0,0⟩,
  ⟨32,33,14,.geometry,0,0⟩,
  ⟨33,35,13,.progression 9,8701358511,168445371⟩,
  ⟨35,66,13,.progression 9,8415286598,158426392⟩,
  ⟨66,67,14,.geometry,0,0⟩,
  ⟨67,70,13,.progression 8,7654400232,133087898⟩,
  ⟨70,72,13,.progression 8,7218203564,119461148⟩,
  ⟨72,75,13,.progression 8,7020433184,113577580⟩,
  ⟨75,76,14,.geometry,0,0⟩,
  ⟨76,79,13,.progression 7,6484072499,98122405⟩,
  ⟨79,80,13,.progression 7,6171069700,89638579⟩,
  ⟨80,81,14,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 89 47 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 47 89 73667015036 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨81,82,13,.progression 7,5752045673,78902655⟩,
  ⟨82,83,14,.geometry,0,0⟩,
  ⟨83,84,13,.progression 6,5276940578,67401848⟩,
  ⟨84,85,13,.progression 6,10039329209,123157621⟩,
  ⟨85,86,13,.progression 5,9482685705,110951208⟩,
  ⟨86,87,13,.progression 5,4531831099,51055676⟩,
  ⟨87,88,14,.geometry,0,0⟩,
  ⟨88,89,14,.geometry,0,0⟩,
  ⟨89,90,13,.progression 5,7943963996,80481718⟩,
  ⟨90,91,12,.progression 4,3740569744,36132189⟩,
  ⟨91,92,12,.progression 4,3686013260,35171504⟩,
  ⟨92,93,12,.progression 4,6834061300,61368473⟩,
  ⟨93,94,12,.progression 4,3265074334,28296988⟩,
  ⟨94,95,12,.progression 4,3145641262,26500816⟩,
  ⟨95,96,12,.progression 4,6034048938,49285379⟩,
  ⟨96,97,12,.progression 3,5699265947,44478790⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 182 89 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 89 182 76224655910 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨97,98,14,.geometry,0,0⟩,
  ⟨98,99,12,.progression 3,10529671095,77183399⟩,
  ⟨99,128,14,.geometry,0,0⟩,
  ⟨128,129,12,.progression 3,2433741517,16804328⟩,
  ⟨129,130,12,.progression 2,6813021136,44543186⟩,
  ⟨130,131,12,.progression 2,6491108422,40786715⟩,
  ⟨131,132,12,.progression 2,2049853379,12334482⟩,
  ⟨132,133,12,.progression 1,3960144840,23181160⟩,
  ⟨133,134,12,.progression 1,5674960305,32027463⟩,
  ⟨134,135,12,.progression 1,3654897530,20073552⟩,
  ⟨135,136,12,.progression 1,1759520587,9385360⟩,
  ⟨136,137,12,.progression 1,6618606957,33739437⟩,
  ⟨137,138,12,.progression 1,1561278501,7636894⟩,
  ⟨138,139,12,.progression 0,4505914596,21372054⟩,
  ⟨139,140,12,.progression 0,4317635517,19784888⟩,
  ⟨140,141,12,.progression 0,4109182751,18109916⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 388 182 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 182 388 64856499967 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨141,142,12,.progression 0,3933188167,16762274⟩,
  ⟨142,143,12,.progression 0,3742632200,15372749⟩,
  ⟨143,144,12,.progression 0,4765445531,18938123⟩,
  ⟨144,145,11,.progression 0,5665058802,21766173⟩,
  ⟨145,146,11,.progression 17,3217950044,11899163⟩,
  ⟨146,147,11,.progression 17,3105253063,11162720⟩,
  ⟨147,148,11,.progression 17,2962956806,10270598⟩,
  ⟨148,149,11,.progression 17,2820176540,9419397⟩,
  ⟨149,150,11,.progression 17,4511623952,14625035⟩,
  ⟨150,151,11,.progression 17,5153897500,16138718⟩,
  ⟨151,152,11,.progression 17,4075383441,12319479⟩,
  ⟨152,153,11,.progression 17,3911773056,11517861⟩,
  ⟨153,154,11,.progression 17,2980782221,8520052⟩,
  ⟨154,155,11,.progression 17,4256287846,11827145⟩,
  ⟨155,156,11,.progression 17,2727447843,7418885⟩,
  ⟨156,157,11,.progression 17,4522728201,11976539⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 835 388 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 388 835 62562520124 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨157,158,11,.progression 17,3093400036,8031397⟩,
  ⟨158,159,11,.progression 17,3563871398,9097059⟩,
  ⟨159,160,11,.progression 16,3392971114,8411300⟩,
  ⟨160,161,11,.progression 16,3775557779,9078723⟩,
  ⟨161,162,11,.progression 16,4628199936,10809719⟩,
  ⟨162,163,11,.progression 16,3919417700,8903853⟩,
  ⟨163,192,11,.progression 16,2815434488,6249906⟩,
  ⟨192,193,11,.progression 16,3577995226,7756376⟩,
  ⟨193,194,11,.progression 16,3422868301,7272903⟩,
  ⟨194,195,11,.progression 16,3708817877,7758795⟩,
  ⟨195,196,11,.progression 16,2344854230,4811443⟩,
  ⟨196,197,11,.progression 16,5210924888,10530942⟩,
  ⟨197,198,11,.progression 16,3197775884,6384890⟩,
  ⟨198,199,11,.progression 16,4420881278,8746704⟩,
  ⟨199,200,11,.progression 16,3236398234,6354514⟩,
  ⟨200,201,11,.progression 16,3104937236,6071230⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1811 835 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 835 1811 57540575359 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨201,202,11,.progression 15,3261716028,6263174⟩,
  ⟨202,256,11,.progression 15,3122848612,5892316⟩,
  ⟨256,257,11,.progression 15,4074190699,7567233⟩,
  ⟨257,258,11,.progression 15,2868662057,5261603⟩,
  ⟨258,260,11,.progression 15,3728244528,6754298⟩,
  ⟨260,261,10,.progression 15,4035504513,7257395⟩,
  ⟨261,262,10,.progression 15,2950348897,5280895⟩,
  ⟨262,264,10,.progression 15,3032395591,5415081⟩,
  ⟨264,265,10,.progression 15,4770152723,8519908⟩,
  ⟨265,266,10,.progression 15,2967113608,5314563⟩,
  ⟨266,267,10,.progression 15,3404434548,6129668⟩,
  ⟨267,269,10,.progression 15,2710279942,4918108⟩,
  ⟨269,270,9,.progression 15,3640524497,6668481⟩,
  ⟨270,271,9,.progression 15,3635757351,6752257⟩,
  ⟨271,273,9,.progression 15,3486174649,6567417⟩,
  ⟨273,274,9,.progression 15,3628864917,6961944⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3942 1811 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1811 3942 55418737501 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨274,275,9,.progression 15,3325625772,6506264⟩,
  ⟨275,277,8,.progression 15,3321745751,6639955⟩,
  ⟨277,278,8,.progression 15,3303925376,6770209⟩,
  ⟨278,279,8,.progression 15,3286656934,6910448⟩,
  ⟨279,281,8,.progression 15,3618589467,7832552⟩,
  ⟨281,282,8,.progression 15,3005814214,6690132⟩,
  ⟨282,283,8,.progression 15,3535234019,8119648⟩,
  ⟨283,284,7,.progression 15,3277972123,7773831⟩,
  ⟨284,286,7,.progression 15,3343390504,8191259⟩,
  ⟨286,287,7,.progression 15,3674865631,9340529⟩,
  ⟨287,288,7,.progression 15,3140114660,8287450⟩,
  ⟨288,290,7,.progression 15,3537816899,9683799⟩,
  ⟨290,291,7,.progression 15,2795555869,7942866⟩,
  ⟨291,320,7,.progression 15,3729807704,11016930⟩,
  ⟨320,322,7,.progression 15,3101134585,9539873⟩,
  ⟨322,323,6,.progression 15,3119768789,9985475⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 8595 3942 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3942 8595 53249249517 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨323,325,6,.progression 15,3693625178,12331527⟩,
  ⟨325,326,6,.progression 15,3591717864,12544308⟩,
  ⟨326,327,6,.progression 15,3373156565,12293108⟩,
  ⟨327,328,6,.progression 15,3168448503,12049225⟩,
  ⟨328,330,6,.progression 15,3214207542,12756447⟩,
  ⟨330,331,5,.progression 15,3242078259,13469816⟩,
  ⟨331,332,5,.progression 15,3152649588,13716887⟩,
  ⟨332,334,5,.progression 15,3590057617,16336936⟩,
  ⟨334,335,5,.progression 15,3336036213,15887038⟩,
  ⟨335,336,5,.progression 15,3239641183,16153449⟩,
  ⟨336,340,5,.progression 14,3144697851,16420928⟩,
  ⟨340,341,5,.progression 14,3580726272,19511349⟩,
  ⟨341,345,5,.progression 14,3428914894,19516988⟩,
  ⟨345,349,5,.progression 14,3081784640,18340323⟩,
  ⟨349,352,5,.progression 14,3338976158,20744597⟩,
  ⟨352,384,4,.geometry,3383110057,21675616⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 18749 8595 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 8595 18749 53813576926 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨384,389,4,.geometry,3089720650,18721355⟩,
  ⟨389,394,4,.geometry,3399961446,19571781⟩,
  ⟨394,398,4,.geometry,3442795367,18747698⟩,
  ⟨398,402,4,.geometry,3450588794,17804280⟩,
  ⟨402,407,4,.geometry,3390851737,16558571⟩,
  ⟨407,411,4,.geometry,3139578897,14543893⟩,
  ⟨411,418,4,.geometry,3358321771,14715124⟩,
  ⟨418,452,4,.geometry,3196380159,13274407⟩,
  ⟨452,458,4,.geometry,3535753735,13882512⟩,
  ⟨458,463,3,.geometry,3197638619,11876198⟩,
  ⟨463,470,3,.geometry,3266756414,11505217⟩,
  ⟨470,475,3,.geometry,3671088939,12241956⟩,
  ⟨475,482,3,.geometry,3305412589,10442129⟩,
  ⟨482,516,3,.geometry,3364084583,10059427⟩,
  ⟨516,522,3,.geometry,3282104899,9300703⟩,
  ⟨522,528,3,.geometry,3311550343,8887814⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 40917 18749 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 18749 40917 53624722007 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨528,533,3,.geometry,3647427357,9256001⟩,
  ⟨533,540,3,.geometry,3209548701,7705470⟩,
  ⟨540,546,3,.geometry,3289971836,7474802⟩,
  ⟨546,581,2,.geometry,3444438576,7413522⟩,
  ⟨581,589,2,.geometry,3444231523,7027648⟩,
  ⟨589,596,2,.geometry,3366699279,6509281⟩,
  ⟨596,604,2,.geometry,3494462462,6401248⟩,
  ⟨604,611,2,.geometry,3439612446,5974406⟩,
  ⟨611,647,2,.geometry,3304631527,5431924⟩,
  ⟨647,654,1,.geometry,3369807888,5247280⟩,
  ⟨654,662,1,.geometry,3319698671,4900835⟩,
  ⟨662,674,1,.geometry,3529146345,4933480⟩,
  ⟨674,716,1,.geometry,3400756979,4500328⟩,
  ⟨716,728,1,.geometry,3488870458,4369231⟩,
  ⟨728,769,1,.geometry,3431638040,4068849⟩,
  ⟨769,782,1,.geometry,3390335224,3801422⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 89305 40917 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 40917 89305 54666293039 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨782,795,1,.geometry,3543882784,3758601⟩,
  ⟨795,837,1,.geometry,3443239461,3454406⟩,
  ⟨837,852,1,.geometry,3467280216,3287866⟩,
  ⟨852,866,1,.geometry,3484060898,3120529⟩,
  ⟨866,910,0,.geometry,3480072728,2944654⟩,
  ⟨910,924,0,.geometry,3468503955,2780574⟩,
  ⟨924,968,0,.geometry,3584051521,2722105⟩,
  ⟨968,981,0,.geometry,3518032072,2529420⟩,
  ⟨981,1024,0,.geometry,3572403988,2430962⟩,
  ⟨1024,1037,0,.geometry,3461612536,2230580⟩,
  ⟨1037,1051,0,.geometry,3642689202,2219767⟩,
  ⟨1051,1097,0,.geometry,3499220937,2017202⟩,
  ⟨1097,1155,0,.geometry,3485604987,1900411⟩,
  ⟨1155,1182,0,.geometry,3615069037,1861981⟩,
  ⟨1182,1238,0,.geometry,3593415962,1749028⟩,
  ⟨1238,1291,0,.geometry,3631411406,1670370⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 194929 89305 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 89305 194929 56531230146 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1291,1345,0,.geometry,3583371124,1556165⟩,
  ⟨1345,1372,0,.geometry,3709547388,1520474⟩,
  ⟨1372,1377,0,.geometry,3644336608,1408518⟩,
  ⟨1377,1410,17,.geometry,3632704933,1327969⟩,
  ⟨1410,1415,17,.geometry,3724462272,1288474⟩,
  ⟨1415,1420,17,.geometry,3636152385,1191447⟩,
  ⟨1420,1425,17,.geometry,3739387169,1159542⟩,
  ⟨1425,1429,17,.geometry,3660008100,1074088⟩,
  ⟨1429,1433,17,.geometry,3659163277,1015644⟩,
  ⟨1433,1439,17,.geometry,3787776360,994111⟩,
  ⟨1439,1443,17,.geometry,3808593967,944989⟩,
  ⟨1443,1476,17,.geometry,3769704373,883522⟩,
  ⟨1476,1480,17,.geometry,3768938755,834493⟩,
  ⟨1480,1485,17,.geometry,3738856644,781496⟩,
  ⟨1485,1490,17,.geometry,3780554178,746440⟩,
  ⟨1490,1495,17,.geometry,3868172869,720300⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 425493 194929 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 194929 425493 59529178074 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1495,1499,17,.geometry,3884999116,682385⟩,
  ⟨1499,1539,17,.geometry,3827810099,633758⟩,
  ⟨1539,1544,17,.geometry,3927481026,613086⟩,
  ⟨1544,1547,17,.geometry,1544705812,231134⟩,
  ⟨1547,1549,17,.off,2408162082,0⟩,
  ⟨1549,1554,17,.off,3977051255,0⟩,
  ⟨1554,1600,17,.off,3972630894,0⟩,
  ⟨1600,1605,17,.off,4064318420,0⟩,
  ⟨1605,1610,17,.off,4057564141,0⟩,
  ⟨1610,1615,17,.off,4090684193,0⟩,
  ⟨1615,1666,17,.off,4163713265,0⟩,
  ⟨1666,1671,17,.off,4220856075,0⟩,
  ⟨1671,1676,17,.off,4225598341,0⟩,
  ⟨1676,1729,17,.off,4329185042,0⟩,
  ⟨1729,1734,16,.off,4348092825,0⟩,
  ⟨1734,1739,16,.off,4386093931,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 884559 425493 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 425493 884559 61431106880 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1739,1795,16,.off,4397869640,0⟩,
  ⟨1795,1800,16,.off,4418319614,0⟩,
  ⟨1800,1856,16,.off,4456506811,0⟩,
  ⟨1856,1861,16,.off,4458581452,0⟩,
  ⟨1861,1920,16,.off,4562742755,0⟩,
  ⟨1920,1925,16,.off,4618563921,0⟩,
  ⟨1925,1985,16,.off,4570903836,0⟩,
  ⟨1985,1991,16,.off,4674268107,0⟩,
  ⟨1991,2051,16,.off,4687448289,0⟩,
  ⟨2051,2058,16,.off,4776477882,0⟩,
  ⟨2058,2122,16,.off,4849681581,0⟩,
  ⟨2122,3524,16,.off,4739878180,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1587383 884559 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 884559 1587383 55211242068 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M89_388 (atoms : Atoms) : Ideal.Paid params 89 388 141081155877 [] :=
  Ideal.Paid.append (o := params) (a := 89) (b := 182) (c := 388)
    (x := 76224655910) (y := 64856499967) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M47_388 (atoms : Atoms) : Ideal.Paid params 47 388 214748170913 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 89) (c := 388)
    (x := 73667015036) (y := 141081155877) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M89_388 atoms)

private theorem M388_1811 (atoms : Atoms) : Ideal.Paid params 388 1811 120103095483 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 835) (c := 1811)
    (x := 62562520124) (y := 57540575359) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1811_8595 (atoms : Atoms) : Ideal.Paid params 1811 8595 108667987018 [] :=
  Ideal.Paid.append (o := params) (a := 1811) (b := 3942) (c := 8595)
    (x := 55418737501) (y := 53249249517) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M388_8595 (atoms : Atoms) : Ideal.Paid params 388 8595 228771082501 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 1811) (c := 8595)
    (x := 120103095483) (y := 108667987018) (xs := []) (ys := [])
    (by decide) (by decide) (M388_1811 atoms) (M1811_8595 atoms)

private theorem M47_8595 (atoms : Atoms) : Ideal.Paid params 47 8595 443519253414 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 388) (c := 8595)
    (x := 214748170913) (y := 228771082501) (xs := []) (ys := [])
    (by decide) (by decide) (M47_388 atoms) (M388_8595 atoms)

private theorem M18749_89305 (atoms : Atoms) : Ideal.Paid params 18749 89305 108291015046 [] :=
  Ideal.Paid.append (o := params) (a := 18749) (b := 40917) (c := 89305)
    (x := 53624722007) (y := 54666293039) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M8595_89305 (atoms : Atoms) : Ideal.Paid params 8595 89305 162104591972 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 18749) (c := 89305)
    (x := 53813576926) (y := 108291015046) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M18749_89305 atoms)

private theorem M89305_425493 (atoms : Atoms) : Ideal.Paid params 89305 425493 116060408220 [] :=
  Ideal.Paid.append (o := params) (a := 89305) (b := 194929) (c := 425493)
    (x := 56531230146) (y := 59529178074) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M425493_1587383 (atoms : Atoms) : Ideal.Paid params 425493 1587383 116642348948 [] :=
  Ideal.Paid.append (o := params) (a := 425493) (b := 884559) (c := 1587383)
    (x := 61431106880) (y := 55211242068) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M89305_1587383 (atoms : Atoms) : Ideal.Paid params 89305 1587383 232702757168 [] :=
  Ideal.Paid.append (o := params) (a := 89305) (b := 425493) (c := 1587383)
    (x := 116060408220) (y := 116642348948) (xs := []) (ys := [])
    (by decide) (by decide) (M89305_425493 atoms) (M425493_1587383 atoms)

private theorem M8595_1587383 (atoms : Atoms) : Ideal.Paid params 8595 1587383 394807349140 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 89305) (c := 1587383)
    (x := 162104591972) (y := 232702757168) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_89305 atoms) (M89305_1587383 atoms)

private theorem M47_1587383 (atoms : Atoms) : Ideal.Paid params 47 1587383 838326602554 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 8595) (c := 1587383)
    (x := 443519253414) (y := 394807349140) (xs := []) (ys := [])
    (by decide) (by decide) (M47_8595 atoms) (M8595_1587383 atoms)

private theorem budget : ticks 161013727799 ≤ params.sharpMainLo - ticks 838326602554 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 161013727799 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 838326602554) (amount := 161013727799)
    valid logRange (M47_1587383 atoms) budget

end Ideal.G572
