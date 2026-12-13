import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G461 and Blocks.VerifiedGroups.V461. -/
namespace Ideal.G461

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨7193714923634245,7236877213176050,29,421806⟩
def heads : Array DesignQuote := #[
  ⟨1,4,5335468050771102440,1780293188815684749,6501587469266035185738653⟩,
  ⟨1,5,10336750176641164003,2819965720341904845,6039464830519184645575856⟩,
  ⟨2,5,13304342995866349838,3189107877602899845,5927917986683737963467595⟩,
  ⟨2,6,24244488494896117691,5010579107695325333,5578338145735150593646169⟩,
  ⟨2,7,39100399506852213102,7351594560704926538,5297479128220900911909297⟩,
  ⟨2,8,58526316427521867005,10255562423277397276,5089415291261601824665154⟩,
  ⟨3,8,88301176060941611573,13373394146905899975,5021796053270985403868737⟩,
  ⟨4,8,130667818233938147049,17249776188607593254,5005687252433006597977156⟩,
  ⟨5,8,177279906065049487302,21005181693826792247,5000933835792291540500951⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17885026433,636123514⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16694480158,557839921⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13916584978,395244399⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12527668625,323705198⟩,
  ⟨22,24,8,.progression 5,11932426249,295281942⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10897235259,249067465⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86310684141 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9643088113,198584953⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8648445281,162870658⟩,
  ⟨35,66,8,.progression 5,8363427016,153384488⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 5,7605340560,129583751⟩,
  ⟨70,72,8,.progression 4,7170745319,116722036⟩,
  ⟨72,75,8,.progression 4,6973698264,111021903⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6439111331,96305855⟩,
  ⟨79,80,7,.progression 4,6126932826,88273322⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 4,5709005569,78112502⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67814653747 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5235135991,66890572⟩,
  ⟨84,85,7,.progression 3,9957047541,122462392⟩,
  ⟨85,86,7,.progression 3,9401833332,110834689⟩,
  ⟨86,87,7,.progression 2,4491939141,51215671⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 2,7867001152,80715442⟩,
  ⟨90,91,7,.progression 1,3702958393,36234433⟩,
  ⟨91,92,7,.progression 1,3648828893,35292075⟩,
  ⟨92,93,7,.progression 1,6763903725,61782594⟩,
  ⟨93,94,7,.progression 1,3231183917,28550896⟩,
  ⟨94,95,7,.progression 1,3112684222,26790476⟩,
  ⟨95,96,7,.progression 1,5970143941,49939693⟩,
  ⟨96,97,7,.progression 0,5637974280,45135803⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10413860825,78457808⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80228797897 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2406335572,17115356⟩,
  ⟨129,130,7,.progression 0,6734598874,45677090⟩,
  ⟨130,131,7,.progression 0,6415185696,42150758⟩,
  ⟨131,132,7,.progression 12,2025428809,12816746⟩,
  ⟨132,133,6,.progression 12,3912053497,24098775⟩,
  ⟨133,134,6,.progression 12,5603973633,33344187⟩,
  ⟨134,135,6,.progression 12,3608127731,20923813⟩,
  ⟨135,136,6,.progression 12,1736428095,9796575⟩,
  ⟨136,137,6,.progression 12,6528033714,35304288⟩,
  ⟨137,138,6,.progression 12,1539032567,8011623⟩,
  ⟨138,139,6,.progression 12,4439929193,22560438⟩,
  ⟨139,140,6,.progression 12,4252442336,21065552⟩,
  ⟨140,141,6,.progression 12,4044861609,19489534⟩,
  ⟨141,142,6,.progression 12,3869598355,18222933⟩,
  ⟨142,143,6,.progression 12,3679828998,16918578⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61143354925 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 12,4682628601,21096837⟩,
  ⟨144,145,6,.progression 12,5565443744,24586714⟩,
  ⟨145,146,6,.progression 11,3160997729,13530732⟩,
  ⟨146,147,6,.progression 11,3050053552,12775552⟩,
  ⟨147,148,6,.progression 11,2909970322,11861450⟩,
  ⟨148,149,6,.progression 11,2769410410,10990211⟩,
  ⟨149,150,6,.progression 11,4429947451,17218972⟩,
  ⟨150,151,6,.progression 11,5059928987,19221537⟩,
  ⟨151,152,6,.progression 11,4000489250,14866309⟩,
  ⟨152,153,6,.progression 11,3839422128,14050208⟩,
  ⟨153,154,6,.progression 11,2925211729,10534548⟩,
  ⟨154,155,6,.progression 11,4176271658,14835179⟩,
  ⟨155,156,6,.progression 11,2675814235,9418470⟩,
  ⟨156,157,6,.progression 11,4436258450,15465731⟩,
  ⟨157,158,6,.progression 11,3033766087,10519861⟩,
  ⟨158,159,6,.progression 11,3494612782,12080662⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60443280088 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3326366712,11380087⟩,
  ⟨160,161,6,.progression 10,3700692886,12446959⟩,
  ⟨161,162,6,.progression 10,4535455239,15030116⟩,
  ⟨162,163,6,.progression 10,3839997738,12567027⟩,
  ⟨163,192,6,.progression 10,2757795991,8944756⟩,
  ⟨192,193,6,.progression 10,3503873613,11280338⟩,
  ⟨193,194,6,.progression 10,3351153307,10740416⟩,
  ⟨194,195,5,.progression 10,3630075193,11611602⟩,
  ⟨195,196,5,.progression 10,2292534971,7340324⟩,
  ⟨196,197,5,.progression 10,5089191609,16358522⟩,
  ⟨197,198,5,.progression 10,3119712418,10092625⟩,
  ⟨198,199,5,.progression 10,4308364740,14057176⟩,
  ⟨199,200,5,.progression 10,3150038359,10406306⟩,
  ⟨200,201,5,.progression 10,3018722633,10099765⟩,
  ⟨201,202,5,.progression 10,3167040871,10771825⟩,
  ⟨202,256,5,.progression 10,3028309887,10485022⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56002939033 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3945443246,13940333⟩,
  ⟨257,258,5,.progression 10,2774348455,10005925⟩,
  ⟨258,260,5,.progression 10,3599777557,13332110⟩,
  ⟨260,261,5,.progression 10,3896546210,14819939⟩,
  ⟨261,262,5,.progression 10,2848992371,11140721⟩,
  ⟨262,264,5,.progression 10,2928487354,11807659⟩,
  ⟨264,265,5,.progression 10,4607112453,19142118⟩,
  ⟨265,266,5,.progression 10,2865997784,12324173⟩,
  ⟨266,267,5,.progression 10,3288758929,14630975⟩,
  ⟨267,269,5,.progression 10,2618485941,12076167⟩,
  ⟨269,270,5,.progression 10,3518290440,16779825⟩,
  ⟨270,271,5,.progression 10,3517149021,17449501⟩,
  ⟨271,273,5,.progression 10,3375512488,17353806⟩,
  ⟨273,274,5,.progression 10,3517414519,18834680⟩,
  ⟨274,275,5,.progression 10,3226925303,17978577⟩,
  ⟨275,277,5,.progression 10,3228990785,18703651⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 53998553016 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,5,.progression 10,3218489117,19436118⟩,
  ⟨278,279,5,.progression 10,3208526023,20180759⟩,
  ⟨279,281,4,.progression 10,3535497206,23261357⟩,
  ⟨281,282,4,.progression 10,2937855809,20152096⟩,
  ⟨282,283,4,.progression 10,3456712669,24805601⟩,
  ⟨283,284,4,.progression 10,3209501082,24044411⟩,
  ⟨284,286,4,.progression 10,3278218832,25620443⟩,
  ⟨286,287,4,.progression 10,3609093757,29545623⟩,
  ⟨287,288,4,.progression 10,3089122729,26484173⟩,
  ⟨288,290,4,.progression 10,3486158584,31221769⟩,
  ⟨290,291,4,.progression 9,2759515493,25778439⟩,
  ⟨291,320,4,.progression 9,3688518507,35935055⟩,
  ⟨320,322,3,.progression 9,3069923917,31264856⟩,
  ⟨322,323,3,.progression 9,3090430197,32858490⟩,
  ⟨323,325,3,.progression 9,3661998516,40737263⟩,
  ⟨325,326,3,.geometry,3564307793,38872204⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 53314068888 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3350485667,34624873⟩,
  ⟨327,328,3,.geometry,3150143019,30852590⟩,
  ⟨328,330,3,.geometry,3198791432,29688667⟩,
  ⟨330,331,3,.geometry,3234462878,28387387⟩,
  ⟨331,332,3,.geometry,3153537275,26162127⟩,
  ⟨332,334,3,.geometry,3600624556,28277660⟩,
  ⟨334,335,2,.geometry,3346469072,24923085⟩,
  ⟨335,336,2,.geometry,3249638142,22940541⟩,
  ⟨336,340,2,.geometry,3154269249,21090628⟩,
  ⟨340,341,2,.geometry,3591477823,22777297⟩,
  ⟨341,345,2,.geometry,3439066932,20662019⟩,
  ⟨345,349,2,.geometry,3090777500,17570141⟩,
  ⟨349,352,1,.geometry,3347138595,18043243⟩,
  ⟨352,384,1,.geometry,3391597588,17338344⟩,
  ⟨384,389,1,.geometry,3100619705,14975228⟩,
  ⟨389,394,1,.geometry,3415266698,15655484⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 53188335445 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3462073462,14996300⟩,
  ⟨398,402,1,.geometry,3473735220,14241659⟩,
  ⟨402,407,1,.geometry,3417588995,13245216⟩,
  ⟨407,411,1,.geometry,3168008568,11633673⟩,
  ⟨411,418,1,.geometry,3393033359,11770641⟩,
  ⟨418,452,1,.geometry,3233506272,10618210⟩,
  ⟨452,458,1,.geometry,3581725109,11104634⟩,
  ⟨458,463,0,.geometry,3242551676,9499782⟩,
  ⟨463,470,0,.geometry,3314157069,9203034⟩,
  ⟨470,475,0,.geometry,3726184913,9792353⟩,
  ⟨475,482,0,.geometry,3356720318,8352669⟩,
  ⟨482,516,0,.geometry,3418133426,8046546⟩,
  ⟨516,522,0,.geometry,3336655155,7439642⟩,
  ⟨522,528,0,.geometry,3368518485,7109373⟩,
  ⟨528,533,0,.geometry,3712449526,7403885⟩,
  ⟨533,540,0,.geometry,3268824398,6163615⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 54634487183 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3352910873,5979103⟩,
  ⟨546,581,0,.geometry,3519724283,5930086⟩,
  ⟨581,589,0,.geometry,3532341321,5621424⟩,
  ⟨589,596,0,.geometry,3465973830,5206783⟩,
  ⟨596,604,0,.geometry,3611716331,5120367⟩,
  ⟨604,611,0,.geometry,3569329596,4778937⟩,
  ⟨611,647,12,.geometry,3434008539,4345005⟩,
  ⟨647,654,12,.geometry,3501519539,4197308⟩,
  ⟨654,662,12,.geometry,3451955350,3920187⟩,
  ⟨662,674,12,.geometry,3672578631,3946300⟩,
  ⟨674,716,12,.geometry,3541822656,3599821⟩,
  ⟨716,728,12,.geometry,3636647004,3494957⟩,
  ⟨728,769,12,.geometry,3580083843,3254682⟩,
  ⟨769,782,12,.geometry,3540232812,3040766⟩,
  ⟨782,795,12,.geometry,3704061407,3006514⟩,
  ⟨795,837,12,.geometry,3602379242,2763189⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 56785490686 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3631238813,2629973⟩,
  ⟨852,866,12,.geometry,3652711825,2496121⟩,
  ⟨866,910,12,.geometry,3653393293,2355438⟩,
  ⟨910,924,12,.geometry,3657792361,2224191⟩,
  ⟨924,968,12,.geometry,3797389663,2177423⟩,
  ⟨968,981,12,.geometry,3745770141,2023294⟩,
  ⟨981,1024,12,.geometry,3823028909,1944538⟩,
  ⟨1024,1037,12,.geometry,3723711889,1784252⟩,
  ⟨1037,1051,12,.geometry,3939965270,1775603⟩,
  ⟨1051,1097,12,.geometry,3805980690,1613572⟩,
  ⟨1097,1155,12,.geometry,3813067702,1520151⟩,
  ⟨1155,1182,12,.geometry,3978624249,1489412⟩,
  ⟨1182,1238,12,.geometry,3979187167,1399061⟩,
  ⟨1238,1287,12,.geometry,3423039329,1135443⟩,
  ⟨1287,1291,12,.off,623139655,0⟩,
  ⟨1291,1345,12,.off,4019328860,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 57293938288 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,12,.off,4188924091,0⟩,
  ⟨1372,1377,11,.off,4130812101,0⟩,
  ⟨1377,1410,11,.off,4124975380,0⟩,
  ⟨1410,1415,11,.off,4247379225,0⟩,
  ⟨1415,1420,11,.off,4164818995,0⟩,
  ⟨1420,1425,11,.off,4302692787,0⟩,
  ⟨1425,1429,11,.off,4231224139,0⟩,
  ⟨1429,1433,11,.off,4251020366,0⟩,
  ⟨1433,1439,11,.off,4422758433,0⟩,
  ⟨1439,1443,11,.off,4470314084,0⟩,
  ⟨1443,1476,11,.off,4448761105,0⟩,
  ⟨1476,1480,11,.off,4472640535,0⟩,
  ⟨1480,1485,11,.off,4462576259,0⟩,
  ⟨1485,1490,11,.off,4538723394,0⟩,
  ⟨1490,1493,11,.off,3825453875,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 421806 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 421806 64283074769 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148043451644 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67814653747) (y := 80228797897) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234354135785 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86310684141) (y := 148043451644) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 116446219121 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60443280088) (y := 56002939033) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 177589574046 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61143354925) (y := 116446219121) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 411943709831 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234354135785) (y := 177589574046) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 106502404333 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 53314068888) (y := 53188335445) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 160500957349 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 53998553016) (y := 106502404333) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 111419977869 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 54634487183) (y := 56785490686) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_421806 (atoms : Atoms) : Ideal.Paid params 98458 421806 121577013057 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 421806)
    (x := 57293938288) (y := 64283074769) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_421806 (atoms : Atoms) : Ideal.Paid params 20670 421806 232996990926 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 421806)
    (x := 111419977869) (y := 121577013057) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_421806 atoms)

private theorem M1996_421806 (atoms : Atoms) : Ideal.Paid params 1996 421806 393497948275 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 421806)
    (x := 160500957349) (y := 232996990926) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_421806 atoms)

private theorem M29_421806 (atoms : Atoms) : Ideal.Paid params 29 421806 805441658106 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 421806)
    (x := 411943709831) (y := 393497948275) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_421806 atoms)

private theorem budget : ticks 194513006913 ≤ params.sharpMainLo - ticks 805441658106 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 194513006913 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 805441658106) (amount := 194513006913)
    valid logRange (M29_421806 atoms) budget

end Ideal.G461
