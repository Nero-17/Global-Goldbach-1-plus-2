import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G633 and Blocks.VerifiedGroups.V633. -/
namespace Ideal.G633

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1265319018496000000,1315931779235840000,53,4256715⟩
def heads : Array DesignQuote := #[
  ⟨1,4,476767779906673244,159083903130317472,7705086447515945853260186⟩,
  ⟨1,5,923673343289597283,251987232386211534,7157420989236626172513751⟩,
  ⟨2,5,1188852188099965884,284973133560214369,7025225878617480042678405⟩,
  ⟨2,6,2166443957062321401,447736634843644499,6610935844444977439355132⟩,
  ⟨2,7,3493941438849002685,656925704314219442,6278087440921770219591135⟩,
  ⟨2,8,5229806349701706840,916419222036632426,6031509223224694078063842⟩,
  ⟨2,9,7433080956940283993,1229056955250906566,5854324241354713777186433⟩,
  ⟨2,10,10065393272722990148,1592150496073671607,5701091958911157147746956⟩,
  ⟨2,11,13204716497250405621,2009254202336510607,5582840898109560870583249⟩,
  ⟨2,12,16839046268807176363,2479386362087357809,5483496824314149906662806⟩,
  ⟨2,13,20950934110429952995,3001696699381282486,5394953604350351957190199⟩,
  ⟨2,14,25581241797992478194,3577627966378612319,5319388215384170489430906⟩,
  ⟨3,13,35053443776624243659,4375571069861514351,5214636241776753303683765⟩,
  ⟨3,14,43197977446902845467,5275548163798060575,5120874297670041128984818⟩,
  ⟨4,14,76591713756356993035,8119937208972271665,5056818605723059909184680⟩,
  ⟨5,14,134045701087932482128,12473974904368394120,5026351453002860103644585⟩,
  ⟨6,14,231955364128910226490,19083999123853601119,5012755511919390421464460⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9670541178,194276823⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8673525137,158230767⟩,
  ⟨35,66,16,.progression 13,8387826003,148651013⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 13,7627928108,124606187⟩,
  ⟨70,72,16,.progression 13,7192293715,111821073⟩,
  ⟨72,75,16,.progression 13,6994774988,106300444⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,16,.progression 12,6459094756,91971833⟩,
  ⟨79,80,16,.progression 11,6146484768,83928329⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,16,.progression 10,5727980716,73658503⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,16,.progression 10,5253458153,62763132⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73290115626 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,16,.progression 9,9992985991,114478300⟩,
  ⟨85,86,15,.progression 9,9436715926,102991669⟩,
  ⟨86,87,15,.progression 8,4508495092,47365901⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7895369814,74224761⟩,
  ⟨90,91,15,.progression 7,3716161221,33186225⟩,
  ⟨91,92,15,.progression 7,3661800565,32293414⟩,
  ⟨92,93,15,.progression 7,6787568765,56245574⟩,
  ⟨93,94,15,.progression 6,3242371361,25900420⟩,
  ⟨94,95,15,.progression 6,3123363779,24182527⟩,
  ⟨95,96,15,.progression 6,5990407527,44809754⟩,
  ⟨96,97,15,.progression 6,5656810112,40393351⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10447814453,69803840⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75125740342 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 5,2413970919,15120792⟩,
  ⟨129,130,15,.progression 5,6755402055,40072177⟩,
  ⟨130,131,15,.progression 4,6434597952,36725000⟩,
  ⟨131,132,15,.progression 4,2031406290,11087801⟩,
  ⟨132,133,15,.progression 4,3923725176,20828211⟩,
  ⟨133,134,15,.progression 4,5621228677,28780047⟩,
  ⟨134,135,15,.progression 4,3619508601,18039884⟩,
  ⟨135,136,15,.progression 4,1742053609,8435403⟩,
  ⟨136,137,15,.progression 3,6550133778,30213172⟩,
  ⟨137,138,15,.progression 3,1544467788,6796234⟩,
  ⟨138,139,15,.progression 3,4456063168,19016951⟩,
  ⟨139,140,15,.progression 3,4268394143,17625056⟩,
  ⟨140,141,14,.progression 2,4059876908,16155906⟩,
  ⟨141,142,14,.progression 2,3883318506,14894866⟩,
  ⟨142,143,14,.progression 2,3692143095,13594117⟩,
  ⟨143,144,14,.progression 2,4697384154,16665541⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66007725977 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5581742616,19025325⟩,
  ⟨145,146,14,.progression 1,3169443733,10345341⟩,
  ⟨146,147,14,.progression 1,3057666692,9711215⟩,
  ⟨147,148,14,.progression 1,2916529058,8943029⟩,
  ⟨148,149,14,.progression 1,2774907212,8210067⟩,
  ⟨149,150,14,.progression 1,4437700391,12758653⟩,
  ⟨150,151,14,.progression 0,5067284176,14000473⟩,
  ⟨151,152,14,.progression 0,4004966487,10613963⟩,
  ⟨152,153,14,.progression 0,3842662650,9866080⟩,
  ⟨153,154,14,.progression 0,2926675863,7244744⟩,
  ⟨154,155,14,.progression 0,4176828680,9976792⟩,
  ⟨155,156,14,.progression 0,2675341916,6215589⟩,
  ⟨156,157,14,.progression 0,4433503885,9935307⟩,
  ⟨157,158,14,.progression 20,3030736269,6571621⟩,
  ⟨158,159,14,.progression 20,3489823036,7322623⟩,
  ⟨159,160,14,.progression 20,3320238939,6703574⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59063495999 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,14,.progression 20,3692102617,7191162⟩,
  ⟨161,162,14,.progression 20,4522617704,8505472⟩,
  ⟨162,163,14,.progression 20,3827033166,6955320⟩,
  ⟨163,192,14,.progression 20,2747074527,4848747⟩,
  ⟨192,193,13,.progression 20,3488147883,5968915⟩,
  ⟨193,194,13,.progression 20,3332100651,5552711⟩,
  ⟨194,195,13,.progression 20,3605849462,5882121⟩,
  ⟨195,196,13,.progression 20,2275425620,3609891⟩,
  ⟨196,197,13,.progression 20,5047295031,7821938⟩,
  ⟨197,198,13,.progression 20,3091614264,4695228⟩,
  ⟨198,199,13,.progression 19,4266246701,6338084⟩,
  ⟨199,200,13,.progression 19,3116356738,4479993⟩,
  ⟨200,201,13,.progression 19,2984003142,4179118⟩,
  ⟨201,202,13,.progression 19,3127623178,4261859⟩,
  ⟨202,256,13,.progression 19,2987771731,3973900⟩,
  ⟨256,257,13,.progression 19,3888660369,5055295⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56089242538 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2731724517,3483222⟩,
  ⟨258,260,13,.progression 19,3540119240,4421832⟩,
  ⟨260,261,13,.progression 19,3827379478,4700850⟩,
  ⟨261,262,13,.progression 19,2794976355,3384262⟩,
  ⟨262,264,13,.progression 19,2869098651,3431129⟩,
  ⟨264,265,13,.progression 19,4507741113,5340847⟩,
  ⟨265,266,13,.progression 19,2799945535,3292341⟩,
  ⟨266,267,13,.progression 19,3208123776,3754703⟩,
  ⟨267,269,13,.progression 18,2550157476,2953819⟩,
  ⟨269,270,13,.progression 18,3421239694,3897708⟩,
  ⟨270,271,13,.progression 18,3413860178,3825216⟩,
  ⟨271,273,13,.progression 18,3270841923,3619397⟩,
  ⟨273,274,13,.progression 18,3401589922,3720794⟩,
  ⟨274,275,13,.progression 18,3114469179,3377554⟩,
  ⟨275,277,13,.progression 18,3110218401,3352819⟩,
  ⟨277,278,13,.progression 18,3093240601,3321830⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 51714604362 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,13,.progression 18,3076776424,3300105⟩,
  ⟨279,281,13,.progression 18,3387146286,3637823⟩,
  ⟨281,282,13,.progression 18,2813272072,3032179⟩,
  ⟨282,283,13,.progression 18,3308390148,3588101⟩,
  ⟨283,284,13,.progression 18,3070184640,3357125⟩,
  ⟨284,286,12,.progression 18,3133566074,3461973⟩,
  ⟨286,287,12,.progression 18,3444565435,3860219⟩,
  ⟨287,288,11,.progression 18,2941666287,3353643⟩,
  ⟨288,290,11,.progression 18,3311343519,3845831⟩,
  ⟨290,291,11,.progression 18,2614212831,3099074⟩,
  ⟨291,320,11,.progression 18,3484470117,4226116⟩,
  ⟨320,322,10,.progression 18,2892733037,3600258⟩,
  ⟨322,323,10,.progression 18,2908389211,3715123⟩,
  ⟨323,325,10,.progression 18,3441544212,4524690⟩,
  ⟨325,326,10,.progression 18,3344634781,4540665⟩,
  ⟨326,327,10,.progression 18,3139312015,4397852⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 50371747866 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,9,.progression 18,2945786126,4264454⟩,
  ⟨328,330,9,.progression 18,2984104944,4470259⟩,
  ⟨330,331,9,.progression 18,3009574408,4675950⟩,
  ⟨331,332,9,.progression 18,2926341146,4720647⟩,
  ⟨332,334,8,.progression 18,3331789809,5579232⟩,
  ⟨334,335,8,.progression 18,3093085472,5387061⟩,
  ⟨335,336,8,.progression 18,3000686497,5441494⟩,
  ⟨336,340,8,.progression 18,2909651418,5499782⟩,
  ⟨340,341,8,.progression 18,3309525966,6515981⟩,
  ⟨341,345,8,.progression 18,3165589722,6500255⟩,
  ⟨345,349,7,.progression 18,2841133717,6092965⟩,
  ⟨349,352,7,.progression 18,3071398865,6876365⟩,
  ⟨352,384,7,.progression 18,3107826120,7266972⟩,
  ⟨384,389,7,.progression 18,2836746242,6949961⟩,
  ⟨389,394,7,.progression 18,3119941541,7978954⟩,
  ⟨394,398,7,.progression 18,3157372178,8459077⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 48907233580 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,7,.progression 18,3162622996,8863832⟩,
  ⟨402,407,7,.progression 18,3105893200,9114220⟩,
  ⟨407,411,6,.progression 18,2873407053,8811659⟩,
  ⟨411,418,6,.progression 17,3067480492,9862006⟩,
  ⟨418,452,6,.progression 17,2913751651,9780601⟩,
  ⟨452,458,6,.progression 17,3216158305,11294257⟩,
  ⟨458,463,6,.progression 17,2903337065,10664998⟩,
  ⟨463,470,6,.progression 17,2966453315,11392846⟩,
  ⟨470,475,5,.geometry,3333034996,13258487⟩,
  ⟨475,482,5,.geometry,2997081588,11309208⟩,
  ⟨482,516,5,.geometry,3046043378,10894728⟩,
  ⟨516,522,5,.geometry,2967620550,10073002⟩,
  ⟨522,528,5,.geometry,2989814463,9625828⟩,
  ⟨528,533,5,.geometry,3287850853,10024587⟩,
  ⟨533,540,5,.geometry,2888445067,8345306⟩,
  ⟨540,546,5,.geometry,2955876012,8095484⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 48836282033 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,5,.geometry,3095359904,8029116⟩,
  ⟨581,589,5,.geometry,3098580673,7611199⟩,
  ⟨589,596,5,.geometry,3032314196,7049790⟩,
  ⟨596,604,4,.geometry,3146397693,6932786⟩,
  ⟨604,611,4,.geometry,3094831193,6470500⟩,
  ⟨611,647,4,.geometry,2971125751,5882972⟩,
  ⟨647,654,4,.geometry,3027604546,5682996⟩,
  ⟨654,662,4,.geometry,2982765987,5307784⟩,
  ⟨662,674,4,.geometry,3171155954,5343139⟩,
  ⟨674,716,4,.geometry,3055986001,4874019⟩,
  ⟨716,728,4,.geometry,3135370174,4732037⟩,
  ⟨728,769,4,.geometry,3084136713,4406712⟩,
  ⟨769,782,4,.geometry,3047219370,4117079⟩,
  ⟨782,795,3,.geometry,3182305244,4070702⟩,
  ⟨795,837,3,.geometry,3084633692,3741248⟩,
  ⟨837,852,3,.geometry,3098481033,3560878⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 49396081081 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,3,.geometry,3105409705,3379647⟩,
  ⟨866,910,3,.geometry,3094257637,3189167⟩,
  ⟨910,924,3,.geometry,3085848577,3011463⟩,
  ⟨924,968,3,.geometry,3190654741,2948139⟩,
  ⟨968,981,3,.geometry,3133946755,2739454⟩,
  ⟨981,1024,3,.geometry,3184556539,2632820⟩,
  ⟨1024,1037,3,.geometry,3087946234,2415799⟩,
  ⟨1037,1051,2,.geometry,3243321849,2404088⟩,
  ⟨1051,1097,2,.geometry,3108799091,2184703⟩,
  ⟨1097,1155,2,.geometry,3089692826,2058214⟩,
  ⟨1155,1182,2,.geometry,3196791085,2016592⟩,
  ⟨1182,1238,2,.geometry,3169833938,1894261⟩,
  ⟨1238,1291,2,.geometry,3195225355,1809071⟩,
  ⟨1291,1345,1,.geometry,3144116320,1685383⟩,
  ⟨1345,1372,1,.geometry,3243000659,1646728⟩,
  ⟨1372,1377,1,.geometry,3173861378,1525476⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 50484803694 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3157873481,1438237⟩,
  ⟨1410,1415,1,.geometry,3239003129,1395463⟩,
  ⟨1415,1420,1,.geometry,3163558457,1290379⟩,
  ⟨1420,1425,1,.geometry,3254833867,1255825⟩,
  ⟨1425,1429,1,.geometry,3187209578,1163276⟩,
  ⟨1429,1433,1,.geometry,3188002115,1099979⟩,
  ⟨1433,1439,1,.geometry,3301688938,1076657⟩,
  ⟨1439,1443,1,.geometry,3321528709,1023456⟩,
  ⟨1443,1476,0,.geometry,3285797690,956885⟩,
  ⟨1476,1480,0,.geometry,3275742937,903785⟩,
  ⟨1480,1485,0,.geometry,3239889170,846387⟩,
  ⟨1485,1490,0,.geometry,3266034001,808420⟩,
  ⟨1490,1495,0,.geometry,3330937001,780109⟩,
  ⟨1495,1499,0,.geometry,3334326785,739046⟩,
  ⟨1499,1539,0,.geometry,3273896780,686381⟩,
  ⟨1539,1544,0,.geometry,3347263373,663992⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 52183714288 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,0,.geometry,3357185956,629566⟩,
  ⟨1549,1554,0,.geometry,3364127594,596331⟩,
  ⟨1554,1600,0,.geometry,3347069728,560387⟩,
  ⟨1600,1605,0,.geometry,3410437869,539406⟩,
  ⟨1605,1610,0,.geometry,3390537804,506410⟩,
  ⟨1610,1615,0,.geometry,3403343745,479575⟩,
  ⟨1615,1666,0,.geometry,3448700675,458499⟩,
  ⟨1666,1671,20,.geometry,3469366760,436307⟩,
  ⟨1671,1676,20,.geometry,3441356144,409748⟩,
  ⟨1676,1729,20,.geometry,3492476014,393690⟩,
  ⟨1729,1734,20,.geometry,3478459087,371079⟩,
  ⟨1734,1739,20,.geometry,3498846781,353097⟩,
  ⟨1739,1795,20,.geometry,3497894710,333891⟩,
  ⟨1795,1800,20,.geometry,3503403625,316174⟩,
  ⟨1800,1856,20,.geometry,3522462151,300412⟩,
  ⟨1856,1861,20,.geometry,3512625180,283135⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1075185 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1075185 55145261530 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1861,1863,20,.geometry,1401445465,108481⟩,
  ⟨1863,1920,20,.off,2180245689,0⟩,
  ⟨1920,1925,20,.off,3613667082,0⟩,
  ⟨1925,1985,20,.off,3563555109,0⟩,
  ⟨1985,1991,20,.off,3630633287,0⟩,
  ⟨1991,2051,20,.off,3626937680,0⟩,
  ⟨2051,2058,20,.off,3681302746,0⟩,
  ⟨2058,2122,20,.off,3722600083,0⟩,
  ⟨2122,2180,20,.off,3681980531,0⟩,
  ⟨2180,2184,20,.off,3761694491,0⟩,
  ⟨2184,2244,20,.off,3782303689,0⟩,
  ⟨2244,2306,20,.off,3810904522,0⟩,
  ⟨2306,2369,20,.off,3889983984,0⟩,
  ⟨2369,2433,20,.off,3894783037,0⟩,
  ⟨2433,2497,20,.off,3934955382,0⟩,
  ⟨2497,2561,20,.off,3977564120,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1075185 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1075185 2235223 56154665378 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,20,.off,4014061463,0⟩,
  ⟨2625,2689,20,.off,4085328929,0⟩,
  ⟨2689,2754,19,.off,4129460232,0⟩,
  ⟨2754,2819,19,.off,4154921460,0⟩,
  ⟨2819,2884,19,.off,4186479480,0⟩,
  ⟨2884,3009,19,.off,4183778652,0⟩,
  ⟨3009,3076,19,.off,4235397461,0⟩,
  ⟨3076,3203,19,.off,4295404039,0⟩,
  ⟨3203,3328,19,.off,4311316774,0⟩,
  ⟨3328,3396,19,.off,4329698958,0⟩,
  ⟨3396,3530,19,.off,4398018627,0⟩,
  ⟨3530,3531,19,.off,4416315166,0⟩,
  ⟨3531,3532,19,.off,4497631783,0⟩,
  ⟨3532,3533,19,.off,910876299,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4256715 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 4256715 56148689323 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141133466319 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75125740342) (y := 66007725977) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 214423581945 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73290115626) (y := 141133466319) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 115152738537 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59063495999) (y := 56089242538) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 102086352228 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 51714604362) (y := 50371747866) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 217239090765 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 115152738537) (y := 102086352228) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 431662672710 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 214423581945) (y := 217239090765) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 97743515613 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 48907233580) (y := 48836282033) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 99880884775 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 49396081081) (y := 50484803694) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 197624400388 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 97743515613) (y := 99880884775) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1075185 (atoms : Atoms) : Ideal.Paid params 225653 1075185 107328975818 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1075185)
    (x := 52183714288) (y := 55145261530) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1075185_4256715 (atoms : Atoms) : Ideal.Paid params 1075185 4256715 112303354701 [] :=
  Ideal.Paid.append (o := params) (a := 1075185) (b := 2235223) (c := 4256715)
    (x := 56154665378) (y := 56148689323) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_4256715 (atoms : Atoms) : Ideal.Paid params 225653 4256715 219632330519 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1075185) (c := 4256715)
    (x := 107328975818) (y := 112303354701) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1075185 atoms) (M1075185_4256715 atoms)

private theorem M9948_4256715 (atoms : Atoms) : Ideal.Paid params 9948 4256715 417256730907 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 4256715)
    (x := 197624400388) (y := 219632330519) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_4256715 atoms)

private theorem M53_4256715 (atoms : Atoms) : Ideal.Paid params 53 4256715 848919403617 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 4256715)
    (x := 431662672710) (y := 417256730907) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_4256715 atoms)

private theorem budget : ticks 150629916764 ≤ params.sharpMainLo - ticks 848919403617 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 150629916764 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 848919403617) (amount := 150629916764)
    valid logRange (M53_4256715 atoms) budget

end Ideal.G633
