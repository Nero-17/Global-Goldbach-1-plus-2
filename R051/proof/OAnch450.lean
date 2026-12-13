import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G450 and Blocks.VerifiedGroups.V450. -/
namespace Ideal.G450

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨6735586773443702,6776000294084364,29,421806⟩
def heads : Array DesignQuote := #[
  ⟨1,4,5513932306660626904,1839841561269522395,6501587474874659413671736⟩,
  ⟨1,5,10682500603634746848,2914289717129020381,6039464835729156661229382⟩,
  ⟨2,5,13749355379558540041,3295779174715089329,5927917991797483583053642⟩,
  ⟨2,6,25055434026264150962,5178176126427361503,5578338150547329561270741⟩,
  ⟨2,7,40408255300389863853,7597495344789646857,5297479132790795560863965⟩,
  ⟨2,8,60483943071291093344,10598596960926314113,5089415295652009251084865⟩,
  ⟨3,8,91254731465040895765,13820715891793153554,5021796057603060784728602⟩,
  ⟨4,8,135038480407413300189,17826757611486525259,5005687256751185647965534⟩,
  ⟨5,8,183209679342626873754,21707776294998424906,5000933840106370033838726⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17885847560,636714743⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16695306377,558437376⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13917424621,395684456⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12528516025,324152573⟩,
  ⟨22,24,8,.progression 5,11933277224,295732696⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10898092890,249524519⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86318711060 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9643954697,199050499⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8649319822,163343766⟩,
  ⟨35,66,8,.progression 5,8364304094,153859973⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 5,7606224554,130065832⟩,
  ⟨70,72,8,.progression 4,7171633525,117060969⟩,
  ⟨72,75,8,.progression 4,6974588563,111362249⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6439797321,96650171⟩,
  ⟨79,80,7,.progression 4,6127621789,88620122⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5709698783,78353607⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67825510336 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5235834351,67124236⟩,
  ⟨84,85,7,.progression 3,9958450261,122933147⟩,
  ⟨85,86,7,.progression 3,9403242816,111309323⟩,
  ⟨86,87,7,.progression 2,4492646580,51360586⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 2,7868431815,81011014⟩,
  ⟨90,91,7,.progression 1,3703677270,36361486⟩,
  ⟨91,92,7,.progression 1,3649548687,35419414⟩,
  ⟨92,93,7,.progression 1,6765352227,62040166⟩,
  ⟨93,94,7,.progression 1,3231910869,28680554⟩,
  ⟨94,95,7,.progression 1,3113413400,26920851⟩,
  ⟨95,96,7,.progression 0,5971607287,50188557⟩,
  ⟨96,97,7,.progression 0,5639444352,45294848⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10416819922,78779758⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80247803777 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2407080021,17196796⟩,
  ⟨129,130,7,.progression 0,6736844503,45923930⟩,
  ⟨130,131,7,.progression 0,6417439935,42399360⟩,
  ⟨131,132,6,.progression 12,2026045695,12862867⟩,
  ⟨132,133,6,.progression 12,3913139810,24191516⟩,
  ⟨133,134,6,.progression 12,5605609432,33484285⟩,
  ⟨134,135,6,.progression 12,3609221459,21017709⟩,
  ⟨135,136,6,.progression 12,1736976709,9843795⟩,
  ⟨136,137,6,.progression 12,6530239509,35494943⟩,
  ⟨137,138,6,.progression 12,1539586692,8059705⟩,
  ⟨138,139,6,.progression 12,4441596954,22705524⟩,
  ⟨139,140,6,.progression 12,4254116031,21211564⟩,
  ⟨140,141,6,.progression 12,4046542176,19636620⟩,
  ⟨141,142,6,.progression 12,3871285016,18370971⟩,
  ⟨142,143,6,.progression 12,3681522567,17067696⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61166713790 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 12,4684895258,21297000⟩,
  ⟨144,145,6,.progression 11,5568288621,24817566⟩,
  ⟨145,146,6,.progression 11,3162712189,13616005⟩,
  ⟨146,147,6,.progression 11,3051772960,12861289⟩,
  ⟨147,148,6,.progression 11,2911696209,11947794⟩,
  ⟨148,149,6,.progression 11,2771143127,11077197⟩,
  ⟨149,150,6,.progression 11,4432844772,17364836⟩,
  ⟨150,151,6,.progression 11,5063419402,19397854⟩,
  ⟨151,152,6,.progression 11,4003410048,15014379⟩,
  ⟨152,153,6,.progression 11,3842352414,14199169⟩,
  ⟨153,154,6,.progression 11,2927564976,10654565⟩,
  ⟨154,155,6,.progression 11,4179815235,15016492⟩,
  ⟨155,156,6,.progression 11,2678183974,9540037⟩,
  ⟨156,157,6,.progression 11,4440423018,15680120⟩,
  ⟨157,158,6,.progression 11,3036750888,10673947⟩,
  ⟨158,159,6,.progression 11,3498205955,12266637⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60488903933 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3329973660,11498143⟩,
  ⟨160,161,6,.progression 10,3704916501,12585664⟩,
  ⟨161,162,6,.progression 10,4540905732,15209713⟩,
  ⟨162,163,6,.progression 10,3844860839,12727811⟩,
  ⟨163,192,6,.progression 10,2761455513,9066109⟩,
  ⟨192,193,6,.progression 10,3508771105,11443280⟩,
  ⟨193,194,6,.progression 10,3356067586,10904410⟩,
  ⟨194,195,5,.progression 10,3634050524,11797101⟩,
  ⟨195,196,5,.progression 10,2295196799,7464940⟩,
  ⟨196,197,5,.progression 10,5095427523,16651338⟩,
  ⟨197,198,5,.progression 10,3123736567,10282120⟩,
  ⟨198,199,5,.progression 10,4314198391,14332608⟩,
  ⟨199,200,5,.progression 10,3154544069,10619674⟩,
  ⟨200,201,5,.progression 10,3023243727,10314392⟩,
  ⟨201,202,5,.progression 10,3172032921,11009458⟩,
  ⟨202,256,5,.progression 10,3033319820,10724120⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56079332158 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3952299853,14268412⟩,
  ⟨257,258,5,.progression 10,2779393483,10247896⟩,
  ⟨258,260,5,.progression 10,3606684414,13664304⟩,
  ⟨260,261,5,.progression 10,3904402653,15198773⟩,
  ⟨261,262,5,.progression 10,2855021718,11432177⟩,
  ⟨262,264,5,.progression 10,2935004599,12123509⟩,
  ⟨264,265,5,.progression 10,4617856313,19664042⟩,
  ⟨265,266,5,.progression 10,2873031031,12666719⟩,
  ⟨266,267,5,.progression 10,3297228926,15044496⟩,
  ⟨267,269,5,.progression 10,2625569947,12422871⟩,
  ⟨269,270,5,.progression 10,3528240602,17267877⟩,
  ⟨270,271,5,.progression 10,3527612040,17963993⟩,
  ⟨271,273,5,.progression 10,3386009939,17871119⟩,
  ⟨273,274,5,.progression 10,3528908375,19402470⟩,
  ⟨274,275,5,.progression 10,3237978874,18525874⟩,
  ⟨275,277,5,.progression 10,3240563878,19277933⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 54142849110 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,5,.progression 10,3230587321,20037845⟩,
  ⟨278,279,4,.progression 10,3218768623,20810088⟩,
  ⟨279,281,4,.progression 10,3545691236,23991821⟩,
  ⟨281,282,4,.progression 10,2946720386,20788566⟩,
  ⟨282,283,4,.progression 10,3467662271,25593448⟩,
  ⟨283,284,4,.progression 10,3220144667,24811771⟩,
  ⟨284,286,4,.progression 10,3289586774,26441618⟩,
  ⟨286,287,4,.progression 10,3622231530,30496640⟩,
  ⟨287,288,4,.progression 10,3100919720,27339902⟩,
  ⟨288,290,4,.progression 10,3500084218,32233862⟩,
  ⟨290,291,4,.progression 9,2771042802,26592338⟩,
  ⟨291,320,3,.progression 9,3704577266,37075875⟩,
  ⟨320,322,3,.progression 9,3079191469,32262502⟩,
  ⟨322,323,3,.progression 9,3100194073,33911546⟩,
  ⟨323,325,3,.progression 9,3674129818,42048210⟩,
  ⟨325,326,3,.geometry,3576718360,38802159⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 53511488725 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3362704226,34562481⟩,
  ⟨327,328,3,.geometry,3162167642,30796996⟩,
  ⟨328,330,3,.geometry,3211566686,29635170⟩,
  ⟨330,331,3,.geometry,3247995137,28336235⟩,
  ⟨331,332,3,.geometry,3167355102,26114985⟩,
  ⟨332,334,2,.geometry,3611438633,28226706⟩,
  ⟨334,335,2,.geometry,3356220802,24878175⟩,
  ⟨335,336,2,.geometry,3259570879,22899204⟩,
  ⟨336,340,2,.geometry,3164384390,21052625⟩,
  ⟨340,341,2,.geometry,3603540584,22736254⟩,
  ⟨341,345,2,.geometry,3451172345,20624787⟩,
  ⟨345,349,1,.geometry,3101768660,17538480⟩,
  ⟨349,352,1,.geometry,3358159988,18010730⟩,
  ⟨352,384,1,.geometry,3403293949,17307101⟩,
  ⟨384,389,1,.geometry,3111849911,14948244⟩,
  ⟨389,394,1,.geometry,3428200402,15627274⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 53374684783 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3475826358,14969277⟩,
  ⟨398,402,1,.geometry,3488182192,14215996⟩,
  ⟨402,407,1,.geometry,3432476635,13221349⟩,
  ⟨407,411,1,.geometry,3182427778,11612710⟩,
  ⟨411,418,1,.geometry,3409199250,11749432⟩,
  ⟨418,452,1,.geometry,3249596884,10599077⟩,
  ⟨452,458,1,.geometry,3600367485,11084625⟩,
  ⟨458,463,0,.geometry,3253163523,9482665⟩,
  ⟨463,470,0,.geometry,3325522853,9186451⟩,
  ⟨470,475,0,.geometry,3739587283,9774708⟩,
  ⟨475,482,0,.geometry,3369370879,8337619⟩,
  ⟨482,516,0,.geometry,3431634042,8032047⟩,
  ⟨516,522,0,.geometry,3350445804,7426237⟩,
  ⟨522,528,0,.geometry,3383086796,7096562⟩,
  ⟨528,533,0,.geometry,3729264219,7390544⟩,
  ⟨533,540,0,.geometry,3284313426,6152508⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 54864797214 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3369518061,5968329⟩,
  ⟨546,581,0,.geometry,3537950432,5919401⟩,
  ⟨581,589,0,.geometry,3551455838,5611295⟩,
  ⟨589,596,0,.geometry,3485569426,5197401⟩,
  ⟨596,604,0,.geometry,3633040377,5111141⟩,
  ⟨604,611,12,.geometry,3586894441,4770326⟩,
  ⟨611,647,12,.geometry,3446235105,4337176⟩,
  ⟨647,654,12,.geometry,3514578436,4189745⟩,
  ⟨654,662,12,.geometry,3465433812,3913123⟩,
  ⟨662,674,12,.geometry,3687599883,3939189⟩,
  ⟨674,716,12,.geometry,3556993095,3593335⟩,
  ⟨716,728,12,.geometry,3652954247,3488660⟩,
  ⟨728,769,12,.geometry,3596874660,3248817⟩,
  ⟨769,782,12,.geometry,3557605963,3035288⟩,
  ⟨782,795,12,.geometry,3723065255,3001097⟩,
  ⟨795,837,12,.geometry,3621689591,2758210⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 57055541155 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3651575712,2625235⟩,
  ⟨852,866,12,.geometry,3674082617,2491624⟩,
  ⟨866,910,12,.geometry,3675708037,2351195⟩,
  ⟨910,924,12,.geometry,3681105512,2220184⟩,
  ⟨924,968,12,.geometry,3822629602,2173500⟩,
  ⟨968,981,12,.geometry,3771733032,2019649⟩,
  ⟨981,1024,12,.geometry,3850647920,1941035⟩,
  ⟨1024,1037,12,.geometry,3751721182,1781038⟩,
  ⟨1037,1051,12,.geometry,3970830044,1772405⟩,
  ⟨1051,1097,12,.geometry,3837002120,1610665⟩,
  ⟨1097,1155,12,.geometry,3845386043,1517413⟩,
  ⟨1155,1182,12,.geometry,4013691907,1486729⟩,
  ⟨1182,1238,12,.geometry,4015623421,1396541⟩,
  ⟨1238,1248,12,.geometry,1601180855,532616⟩,
  ⟨1248,1291,12,.off,2483101390,0⟩,
  ⟨1291,1345,12,.off,4058979888,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 57730919111 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4229646107,0⟩,
  ⟨1372,1377,11,.off,4155410905,0⟩,
  ⟨1377,1410,11,.off,4150599824,0⟩,
  ⟨1410,1415,11,.off,4274922446,0⟩,
  ⟨1415,1420,11,.off,4192975887,0⟩,
  ⟨1420,1425,11,.off,4333018857,0⟩,
  ⟨1425,1429,11,.off,4262292518,0⟩,
  ⟨1429,1433,11,.off,4283530384,0⟩,
  ⟨1433,1439,11,.off,4457967588,0⟩,
  ⟨1439,1443,11,.off,4507337361,0⟩,
  ⟨1443,1476,11,.off,4487085438,0⟩,
  ⟨1476,1480,11,.off,4512683792,0⟩,
  ⟨1480,1485,11,.off,4504085481,0⟩,
  ⟨1485,1490,11,.off,4582532458,0⟩,
  ⟨1490,1493,11,.off,3863653547,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 421806 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 421806 64797742593 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148073314113 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67825510336) (y := 80247803777) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234392025173 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86318711060) (y := 148073314113) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 116568236091 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60488903933) (y := 56079332158) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 177734949881 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61166713790) (y := 116568236091) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 412126975054 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234392025173) (y := 177734949881) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 106886173508 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 53511488725) (y := 53374684783) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 161029022618 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 54142849110) (y := 106886173508) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 111920338369 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 54864797214) (y := 57055541155) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_421806 (atoms : Atoms) : Ideal.Paid params 98458 421806 122528661704 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 421806)
    (x := 57730919111) (y := 64797742593) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_421806 (atoms : Atoms) : Ideal.Paid params 20670 421806 234449000073 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 421806)
    (x := 111920338369) (y := 122528661704) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_421806 atoms)

private theorem M1996_421806 (atoms : Atoms) : Ideal.Paid params 1996 421806 395478022691 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 421806)
    (x := 161029022618) (y := 234449000073) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_421806 atoms)

private theorem M29_421806 (atoms : Atoms) : Ideal.Paid params 29 421806 807604997745 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 421806)
    (x := 412126975054) (y := 395478022691) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_421806 atoms)

private theorem budget : ticks 192348156417 ≤ params.sharpMainLo - ticks 807604997745 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 192348156417 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 807604997745) (amount := 192348156417)
    valid logRange (M29_421806 atoms) budget

end Ideal.G450
