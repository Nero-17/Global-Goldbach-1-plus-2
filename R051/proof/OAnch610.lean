import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G610 and Blocks.VerifiedGroups.V610. -/
namespace Ideal.G610

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨540800000000000000,562432000000000000,53,3079677⟩
def heads : Array DesignQuote := #[
  ⟨1,4,729270406320867656,243336868356104818,7705086455451397601625325⟩,
  ⟨1,5,1412863162340177515,385443044758292015,7157420996608038458372544⟩,
  ⟨2,5,1818484280445214750,435898720874124772,7025225885852744872070149⟩,
  ⟨2,6,3313821783709077746,684863951834922959,6610935851253565864997464⟩,
  ⟨2,7,5344379770885231810,1004842353531533231,6278087447387558799486076⟩,
  ⟨2,8,7999582070802007365,1401767112848980513,6031509229436532288672030⟩,
  ⟨2,9,11369740531100454601,1879981975781989475,5854324247384069560927435⟩,
  ⟨2,10,15396160848844830021,2435374717634468224,5701091964782699337584060⟩,
  ⟨2,11,20198111880516977336,3073382131738334867,5582840903859316550486181⟩,
  ⟨2,12,25757231597744285936,3792502578346620478,5483496829961591341364289⟩,
  ⟨2,13,32046830580521123484,4591435463988793465,5394953609906602922523992⟩,
  ⟨2,14,39129411553265351122,5472387641687692670,5319388220862596825271945⟩,
  ⟨3,13,53618218762357447858,6692932097205749627,5214636247147295810086957⟩,
  ⟨3,14,66076207033062293765,8069549110753310621,5120874302944018413393440⟩,
  ⟨4,14,117155714478909951826,12420364680522908231,5056818610931066375989136⟩,
  ⟨5,14,205038104715397722479,19080359039815253671,5026351458179488516228876⟩,
  ⟨6,14,354802039205280094139,29191140593935941947,5012755517082016403942820⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9686761516,198761913⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8689860128,162777558⟩,
  ⟨35,66,16,.progression 13,8404197484,153217164⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 11,7644399097,128855906⟩,
  ⟨70,72,16,.progression 11,7208825293,115575079⟩,
  ⟨72,75,15,.progression 10,7010968624,109819895⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,15,.progression 10,6473835025,94786325⟩,
  ⟨79,80,15,.progression 9,6160376869,86548083⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 9,5740737313,75975701⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 8,5264927223,64770797⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73475976993 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 8,10014529636,118174006⟩,
  ⟨85,86,15,.progression 7,9457044052,106390880⟩,
  ⟨86,87,15,.progression 7,4518690035,48921400⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 6,7915940443,76901032⟩,
  ⟨90,91,15,.progression 6,3726487140,34421818⟩,
  ⟨91,92,15,.progression 6,3672136982,33505754⟩,
  ⟨92,93,15,.progression 5,6808343671,58410913⟩,
  ⟨93,94,15,.progression 5,3252789733,26855068⟩,
  ⟨94,95,15,.progression 5,3133807643,25086212⟩,
  ⟨95,96,15,.progression 5,6011352395,46511834⟩,
  ⟨96,97,15,.progression 5,5677832000,41964898⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 4,10490075235,72832267⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75369005047 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 4,2424589652,15783453⟩,
  ⟨129,130,15,.progression 4,6787398853,41846042⟩,
  ⟨130,131,15,.progression 4,6466693349,38419801⟩,
  ⟨131,132,14,.progression 3,2041878262,11631512⟩,
  ⟨132,133,14,.progression 3,3943825113,21844102⟩,
  ⟨133,134,14,.progression 3,5649774345,30173146⟩,
  ⟨134,135,14,.progression 3,3637762391,18907718⟩,
  ⟨135,136,14,.progression 3,1750769632,8838276⟩,
  ⟨136,137,14,.progression 2,6582460403,31730050⟩,
  ⟨137,138,14,.progression 2,1551984555,7127536⟩,
  ⟨138,139,14,.progression 2,4477536968,19923940⟩,
  ⟨139,140,14,.progression 2,4288728676,18443767⟩,
  ⟨140,141,14,.progression 1,4079684185,16858690⟩,
  ⟨141,142,14,.progression 1,3903184372,15576495⟩,
  ⟨142,143,14,.progression 1,3712075381,14254191⟩,
  ⟨143,144,14,.progression 1,4724042871,17521788⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66351269515 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5615177109,20087120⟩,
  ⟨145,146,14,.progression 0,3189576861,10953854⟩,
  ⟨146,147,14,.progression 0,3077847377,10270593⟩,
  ⟨147,148,14,.progression 0,2936772035,9442823⟩,
  ⟨148,149,14,.progression 0,2795215864,8652928⟩,
  ⟨149,150,14,.progression 0,4471639071,13424816⟩,
  ⟨150,151,14,.progression 0,5108141623,14799769⟩,
  ⟨151,152,14,.progression 0,4039130869,11284591⟩,
  ⟨152,153,14,.progression 0,3876918252,10540266⟩,
  ⟨153,154,14,.progression 20,2954167041,7733577⟩,
  ⟨154,155,14,.progression 20,4218197222,10616451⟩,
  ⟨155,156,14,.progression 20,2702991646,6596146⟩,
  ⟨156,157,13,.progression 20,4480905516,10501835⟩,
  ⟨157,158,13,.progression 20,3062867713,6959176⟩,
  ⟨158,159,13,.progression 20,3526514016,7790218⟩,
  ⟨159,160,13,.progression 20,3354777046,7174226⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59577667650 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,13,.progression 20,3730092546,7743696⟩,
  ⟨161,162,13,.progression 20,4568612846,9220339⟩,
  ⟨162,163,13,.progression 20,3865465822,7594799⟩,
  ⟨163,192,13,.progression 20,2774334238,5331062⟩,
  ⟨192,193,13,.progression 20,3522282029,6616025⟩,
  ⟨193,194,13,.progression 20,3366339654,6203546⟩,
  ⟨194,195,13,.progression 19,3644468440,6590965⟩,
  ⟨195,196,13,.progression 19,2301266148,4018357⟩,
  ⟨196,197,13,.progression 19,5107793068,8650945⟩,
  ⟨197,198,13,.progression 19,3130630861,5159162⟩,
  ⟨198,199,13,.progression 19,4322774985,6953865⟩,
  ⟨199,200,13,.progression 19,3159988977,4956848⟩,
  ⟨200,201,13,.progression 19,3027760679,4658645⟩,
  ⟨201,202,13,.progression 19,3175909977,4792613⟩,
  ⟨202,256,13,.progression 19,3036204190,4507762⟩,
  ⟨256,257,13,.progression 19,3954907275,5787612⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56787617976 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2780442824,4023182⟩,
  ⟨258,260,13,.progression 19,3606775428,5162882⟩,
  ⟨260,261,13,.progression 19,3903156695,5545690⟩,
  ⟨261,262,13,.progression 19,2853098588,4034049⟩,
  ⟨262,264,13,.progression 18,2931888129,4093255⟩,
  ⟨264,265,13,.progression 18,4611196276,6326153⟩,
  ⟨265,266,13,.progression 18,2867631174,3868610⟩,
  ⟨266,267,13,.progression 18,3289591714,4377758⟩,
  ⟨267,269,13,.progression 18,2618256548,3444359⟩,
  ⟨269,270,13,.progression 18,3516843536,4588236⟩,
  ⟨270,271,13,.progression 18,3514334566,4553152⟩,
  ⟨271,273,13,.progression 18,3371596757,4351325⟩,
  ⟨273,274,13,.progression 18,3511847122,4524141⟩,
  ⟨274,275,12,.progression 18,3218865223,4151906⟩,
  ⟨275,277,12,.progression 18,3216746119,4165351⟩,
  ⟨277,278,11,.progression 18,3198633028,4173192⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 53082286968 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,11,.progression 18,3180948884,4190520⟩,
  ⟨279,281,11,.progression 18,3501026064,4671332⟩,
  ⟨281,282,11,.progression 18,2907227670,3932699⟩,
  ⟨282,283,10,.progression 18,3415792983,4702799⟩,
  ⟨283,284,10,.progression 18,3166873284,4442837⟩,
  ⟨284,286,10,.progression 18,3229851629,4623826⟩,
  ⟨286,287,10,.progression 18,3549788680,5205780⟩,
  ⟨287,288,10,.progression 18,3032986842,4564384⟩,
  ⟨288,290,9,.progression 18,3414743811,5277807⟩,
  ⟨290,291,9,.progression 18,2695905016,4286709⟩,
  ⟨291,320,9,.progression 18,3593444126,5890512⟩,
  ⟨320,322,9,.progression 18,2984711480,5055524⟩,
  ⟨322,323,8,.progression 18,3002205522,5250972⟩,
  ⟨323,325,8,.progression 18,3552140863,6436354⟩,
  ⟨325,326,8,.progression 18,3451669323,6500005⟩,
  ⟨326,327,8,.progression 18,3239365874,6330231⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 52000044342 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,8,.progression 18,3040575140,6169414⟩,
  ⟨328,330,8,.progression 18,3082166534,6497555⟩,
  ⟨330,331,7,.progression 18,3109396356,6827095⟩,
  ⟨331,332,7,.progression 18,3022475406,6920967⟩,
  ⟨332,334,7,.progression 18,3440494180,8210029⟩,
  ⟨334,335,7,.progression 18,3195753041,7954523⟩,
  ⟨335,336,7,.progression 18,3102078961,8060503⟩,
  ⟨336,340,7,.progression 18,3009802694,8170861⟩,
  ⟨340,341,7,.progression 18,3425555269,9705925⟩,
  ⟨341,345,7,.progression 18,3278723652,9706110⟩,
  ⟨345,349,6,.progression 18,2943791648,9118544⟩,
  ⟨349,352,6,.progression 18,3183762584,10311423⟩,
  ⟨352,384,6,.progression 18,3222990180,10916979⟩,
  ⟨384,389,6,.progression 18,2943359061,10459154⟩,
  ⟨389,394,6,.progression 18,3238767698,12025320⟩,
  ⟨394,398,6,.progression 17,3279413874,12753890⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 50662914570 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,5,.progression 17,3284559281,13349541⟩,
  ⟨402,407,5,.progression 17,3222737140,13712924⟩,
  ⟨407,411,5,.progression 17,2979365532,13246351⟩,
  ⟨411,418,5,.progression 17,3181620376,14815304⟩,
  ⟨418,452,5,.geometry,3023146197,14083757⟩,
  ⟨452,458,5,.geometry,3338076550,14728939⟩,
  ⟨458,463,5,.geometry,3014491936,12600299⟩,
  ⟨463,470,5,.geometry,3081176013,12206698⟩,
  ⟨470,475,5,.geometry,3464366207,12988357⟩,
  ⟨475,482,5,.geometry,3120969986,11078793⟩,
  ⟨482,516,4,.geometry,3177891099,10672758⟩,
  ⟨516,522,4,.geometry,3096434825,9867773⟩,
  ⟨522,528,4,.geometry,3119974789,9429711⟩,
  ⟨528,533,4,.geometry,3431437477,9820345⟩,
  ⟨533,540,4,.geometry,3014997193,8175278⟩,
  ⟨540,546,4,.geometry,3085814155,7930546⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 50825766130 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3231907100,7865530⟩,
  ⟨581,589,4,.geometry,3235767808,7456128⟩,
  ⟨589,596,4,.geometry,3167077953,6906157⟩,
  ⟨596,604,4,.geometry,3291744358,6791536⟩,
  ⟨604,611,4,.geometry,3244577121,6338670⟩,
  ⟨611,647,3,.geometry,3116950572,5763112⟩,
  ⟨647,654,3,.geometry,3175663969,5567210⟩,
  ⟨654,662,3,.geometry,3128085184,5199642⟩,
  ⟨662,674,3,.geometry,3325037665,5234278⟩,
  ⟨674,716,3,.geometry,3203662262,4774715⟩,
  ⟨716,728,3,.geometry,3286225173,4635626⟩,
  ⟨728,769,3,.geometry,3231864803,4316930⟩,
  ⟨769,782,3,.geometry,3192490010,4033197⟩,
  ⟨782,795,3,.geometry,3336560198,3987765⟩,
  ⟨795,837,2,.geometry,3239811207,3665023⟩,
  ⟨837,852,2,.geometry,3252560676,3488329⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 51746009907 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,2,.geometry,3257949570,3310790⟩,
  ⟨866,910,2,.geometry,3244306791,3124191⟩,
  ⟨910,924,2,.geometry,3233477089,2950107⟩,
  ⟨924,968,2,.geometry,3341143286,2888073⟩,
  ⟨968,981,2,.geometry,3279540702,2683640⟩,
  ⟨981,1024,1,.geometry,3328818468,2579179⟩,
  ⟨1024,1037,1,.geometry,3222684558,2366579⟩,
  ⟨1037,1051,1,.geometry,3388031052,2355107⟩,
  ⟨1051,1097,1,.geometry,3251400956,2140192⟩,
  ⟨1097,1155,1,.geometry,3235450510,2016280⟩,
  ⟨1155,1182,1,.geometry,3352016931,1975506⟩,
  ⟨1182,1238,1,.geometry,3328262077,1855667⟩,
  ⟨1238,1291,1,.geometry,3359626700,1772213⟩,
  ⟨1291,1345,1,.geometry,3311226366,1651045⟩,
  ⟨1345,1372,1,.geometry,3423584511,1613177⟩,
  ⟨1372,1377,1,.geometry,3359053535,1494395⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 52953349243 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,0,.geometry,3344476988,1408935⟩,
  ⟨1410,1415,0,.geometry,3427776803,1367032⟩,
  ⟨1415,1420,0,.geometry,3345325751,1264089⟩,
  ⟨1420,1425,0,.geometry,3439028977,1230239⟩,
  ⟨1425,1429,0,.geometry,3364732813,1139575⟩,
  ⟨1429,1433,0,.geometry,3362601176,1077568⟩,
  ⟨1433,1439,0,.geometry,3479331321,1054721⟩,
  ⟨1439,1443,0,.geometry,3496930470,1002604⟩,
  ⟨1443,1476,0,.geometry,3459641107,937389⟩,
  ⟨1476,1480,0,.geometry,3457307368,885371⟩,
  ⟨1480,1485,0,.geometry,3428021660,829143⟩,
  ⟨1485,1490,0,.geometry,3464508773,791949⟩,
  ⟨1490,1495,0,.geometry,3542914144,764215⟩,
  ⟨1495,1499,0,.geometry,3556378245,723989⟩,
  ⟨1499,1539,0,.geometry,3502031123,672397⟩,
  ⟨1539,1544,20,.geometry,3576346136,650464⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 55263152535 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,20,.geometry,3581736788,616740⟩,
  ⟨1549,1554,20,.geometry,3583750931,584182⟩,
  ⟨1554,1600,20,.geometry,3559977765,548969⟩,
  ⟨1600,1605,20,.geometry,3621521759,528417⟩,
  ⟨1605,1610,20,.geometry,3594369366,496093⟩,
  ⟨1610,1615,20,.geometry,3601635825,469804⟩,
  ⟨1615,1666,20,.geometry,3643079336,449157⟩,
  ⟨1666,1671,20,.geometry,3669333169,427418⟩,
  ⟨1671,1676,20,.geometry,3649095719,401400⟩,
  ⟨1676,1729,20,.geometry,3713172045,385670⟩,
  ⟨1729,1732,20,.geometry,2171245237,215247⟩,
  ⟨1732,1734,20,.off,1536381577,0⟩,
  ⟨1734,1739,20,.off,3740986795,0⟩,
  ⟨1739,1795,20,.off,3751084292,0⟩,
  ⟨1795,1800,20,.off,3768575687,0⟩,
  ⟨1800,1856,20,.off,3801190988,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 54992260376 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3802997897,0⟩,
  ⟨1861,1920,20,.off,3891875068,0⟩,
  ⟨1920,1925,20,.off,3939513484,0⟩,
  ⟨1925,1985,20,.off,3898877189,0⟩,
  ⟨1985,1991,20,.off,3987053021,0⟩,
  ⟨1991,2051,20,.off,3998294869,0⟩,
  ⟨2051,2058,20,.off,4074224886,0⟩,
  ⟨2058,2122,20,.off,4136644926,0⟩,
  ⟨2122,2180,20,.off,4108482824,0⟩,
  ⟨2180,2184,20,.off,4215320144,0⟩,
  ⟨2184,2244,19,.off,4237165210,0⟩,
  ⟨2244,2306,19,.off,4257188606,0⟩,
  ⟨2306,2369,19,.off,4332967392,0⟩,
  ⟨2369,2433,19,.off,4325380494,0⟩,
  ⟨2433,2497,19,.off,4356665912,0⟩,
  ⟨2497,2561,19,.off,4390058936,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 65952710858 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4416141630,0⟩,
  ⟨2625,2689,19,.off,4479737384,0⟩,
  ⟨2689,2754,19,.off,4525680763,0⟩,
  ⟨2754,2819,19,.off,4570781797,0⟩,
  ⟨2819,2884,19,.off,4623428871,0⟩,
  ⟨2884,3009,19,.off,4638876940,0⟩,
  ⟨3009,3528,19,.off,2671472148,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 3079677 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 3079677 29926119533 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141720274562 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75369005047) (y := 66351269515) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 215196251555 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73475976993) (y := 141720274562) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 116365285626 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59577667650) (y := 56787617976) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 105082331310 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 53082286968) (y := 52000044342) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 221447616936 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 116365285626) (y := 105082331310) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 436643868491 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 215196251555) (y := 221447616936) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 101488680700 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 50662914570) (y := 50825766130) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 104699359150 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 51746009907) (y := 52953349243) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 206188039850 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 101488680700) (y := 104699359150) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 110255412911 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 55263152535) (y := 54992260376) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_3079677 (atoms : Atoms) : Ideal.Paid params 1023986 3079677 95878830391 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 3079677)
    (x := 65952710858) (y := 29926119533) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_3079677 (atoms : Atoms) : Ideal.Paid params 225653 3079677 206134243302 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 3079677)
    (x := 110255412911) (y := 95878830391) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_3079677 atoms)

private theorem M9948_3079677 (atoms : Atoms) : Ideal.Paid params 9948 3079677 412322283152 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 3079677)
    (x := 206188039850) (y := 206134243302) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_3079677 atoms)

private theorem M53_3079677 (atoms : Atoms) : Ideal.Paid params 53 3079677 848966151643 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 3079677)
    (x := 436643868491) (y := 412322283152) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_3079677 atoms)

private theorem budget : ticks 150344492385 ≤ params.sharpMainLo - ticks 848966151643 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 150344492385 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 848966151643) (amount := 150344492385)
    valid logRange (M53_3079677 atoms) budget

end Ideal.G610
