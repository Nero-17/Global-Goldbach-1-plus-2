import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G628 and Blocks.VerifiedGroups.V628. -/
namespace Ideal.G628

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1040000000000000000,1081600000000000000,53,4256715⟩
def heads : Array DesignQuote := #[
  ⟨1,4,525884353567322535,175472711233832319,7705086449059542516455727⟩,
  ⟨1,5,1018830087418887952,277946932361201586,7157420990670506406217452⟩,
  ⟨2,5,1311327631721202535,314331037840132696,7025225880024877000297868⟩,
  ⟨2,6,2389630815038749746,493862419068054640,6610935845769377701389174⟩,
  ⟨2,7,3853886966290523949,724602125966086113,6278087442179489375770222⟩,
  ⟨2,8,5768580522682247380,1010828640442890261,6031509224433015045572817⟩,
  ⟨2,9,8198836280828521933,1355674282281139735,5854324242527538433441038⟩,
  ⟨2,10,11102329174952892043,1756173684080897485,5701091960053284051097053⟩,
  ⟨2,11,14565065197459740856,2216247373269078418,5582840899227997975757036⟩,
  ⟨2,12,18573803299039289259,2734812502024564379,5483496825412684940410998⟩,
  ⟨2,13,23109297462907142247,3310931199057940987,5394953605431148705999515⟩,
  ⟨2,14,28216619041775419181,3946194848715641969,5319388216449828863991497⟩,
  ⟨3,13,38664646372137572691,4826341972487081618,5214636242821426216494517⟩,
  ⟨3,14,47648229175314352884,5819034618405040786,5120874298695930264995180⟩,
  ⟨4,14,84482185101708099216,8956452344142320603,5056818606736116463364644⟩,
  ⟨5,14,147855076845189939199,13759042576037769743,5026351454009813028021520⟩,
  ⟨6,14,255851384183147756826,21050030842551588088,5012755512923619606214020⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9673696343,195149258⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8676702604,159115205⟩,
  ⟨35,66,16,.progression 13,8391010569,149539217⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 13,7631132029,125504840⟩,
  ⟨70,72,16,.progression 13,7195509422,112726141⟩,
  ⟨72,75,16,.progression 13,6997996554,107208636⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,16,.progression 11,6462332532,92616093⟩,
  ⟨79,80,16,.progression 11,6149732676,84515638⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,16,.progression 10,5731243114,74150426⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,16,.progression 9,5256738084,63233316⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73329852697 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 9,9998218112,115295520⟩,
  ⟨85,86,15,.progression 8,9440670134,103767450⟩,
  ⟨86,87,15,.progression 8,4510478203,47696785⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7899371193,74749780⟩,
  ⟨90,91,15,.progression 7,3718169809,33450731⟩,
  ⟨91,92,15,.progression 7,3663811195,32558418⟩,
  ⟨92,93,15,.progression 6,6791609880,56772036⟩,
  ⟨93,94,15,.progression 6,3244397933,26104631⟩,
  ⟨94,95,15,.progression 6,3125395309,24387701⟩,
  ⟨95,96,15,.progression 6,5994481703,45222262⟩,
  ⟨96,97,15,.progression 5,5660899270,40708881⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10456034981,70416601⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75174668518 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 5,2416036465,15275493⟩,
  ⟨129,130,15,.progression 4,6761626042,40489203⟩,
  ⟨130,131,15,.progression 4,6440841119,37054671⟩,
  ⟨131,132,15,.progression 4,2033494485,11198437⟩,
  ⟨132,133,15,.progression 4,3927910811,21050446⟩,
  ⟨133,134,15,.progression 4,5627525310,29115298⟩,
  ⟨134,135,15,.progression 4,3623715537,18264340⟩,
  ⟨135,136,15,.progression 3,1744162105,8529224⟩,
  ⟨136,137,15,.progression 3,6558600337,30514035⟩,
  ⟨137,138,15,.progression 3,1546592117,6871999⟩,
  ⟨138,139,14,.progression 3,4461681752,19245346⟩,
  ⟨139,140,14,.progression 3,4272827503,17854666⟩,
  ⟨140,141,14,.progression 2,4063729801,16297070⟩,
  ⟨141,142,14,.progression 2,3887182796,15036825⟩,
  ⟨142,143,14,.progression 2,3696020305,13736978⟩,
  ⟨143,144,14,.progression 1,4702569783,16842004⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66081892303 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5588246262,19231864⟩,
  ⟨145,146,14,.progression 1,3173360010,10470135⟩,
  ⟨146,147,14,.progression 1,3061592220,9836579⟩,
  ⟨147,148,14,.progression 1,2920466703,9069142⟩,
  ⟨148,149,14,.progression 0,2778857632,8334791⟩,
  ⟨149,150,14,.progression 0,4444302111,12891734⟩,
  ⟨150,151,14,.progression 0,5075231728,14155951⟩,
  ⟨151,152,14,.progression 0,4011612111,10744413⟩,
  ⟨152,153,14,.progression 0,3849326017,9997222⟩,
  ⟨153,154,14,.progression 0,2932023421,7350316⟩,
  ⟨154,155,14,.progression 0,4184875650,10136150⟩,
  ⟨155,156,14,.progression 0,2680720316,6322364⟩,
  ⟨156,157,14,.progression 20,4442948857,10067326⟩,
  ⟨157,158,14,.progression 20,3037501583,6647008⟩,
  ⟨158,159,14,.progression 20,3497962752,7413579⟩,
  ⟨159,160,14,.progression 20,3328404417,6795125⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59166895489 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,14,.progression 20,3701658012,7298640⟩,
  ⟨161,162,14,.progression 20,4534940857,8644527⟩,
  ⟨162,163,14,.progression 20,3838021150,7079710⟩,
  ⟨163,192,13,.progression 20,2753781841,4942566⟩,
  ⟨192,193,13,.progression 20,3494787625,6094790⟩,
  ⟨193,194,13,.progression 20,3338760790,5679311⟩,
  ⟨194,195,13,.progression 20,3613361589,6025237⟩,
  ⟨195,196,13,.progression 20,2280452095,3705955⟩,
  ⟨196,197,13,.progression 20,5059063053,8047495⟩,
  ⟨197,198,13,.progression 19,3099203736,4817811⟩,
  ⟨198,199,13,.progression 19,4277242530,6457865⟩,
  ⟨199,200,13,.progression 19,3124844040,4572751⟩,
  ⟨200,201,13,.progression 19,2992514817,4272395⟩,
  ⟨201,202,13,.progression 19,3137015881,4365101⟩,
  ⟨202,256,13,.progression 19,2997192767,4077747⟩,
  ⟨256,257,13,.progression 19,3901546655,5197745⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56235667084 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2741201156,3588254⟩,
  ⟨258,260,13,.progression 19,3553085140,4565980⟩,
  ⟨260,261,13,.progression 19,3842119591,4865188⟩,
  ⟨261,262,13,.progression 19,2806282237,3510658⟩,
  ⟨262,264,13,.progression 19,2881312402,3568062⟩,
  ⟨264,265,13,.progression 19,4527865115,5567060⟩,
  ⟨265,266,13,.progression 19,2813111682,3440763⟩,
  ⟨266,267,13,.progression 18,3223970843,3906490⟩,
  ⟨267,269,13,.progression 18,2563404043,3049238⟩,
  ⟨269,270,13,.progression 18,3439836464,4032029⟩,
  ⟨270,271,13,.progression 18,3433404362,3966813⟩,
  ⟨271,273,13,.progression 18,3290440659,3761771⟩,
  ⟨273,274,13,.progression 18,3423037049,3877060⟩,
  ⟨274,275,13,.progression 18,3135083872,3528180⟩,
  ⟨275,277,13,.progression 18,3131791067,3510872⟩,
  ⟨277,278,13,.progression 18,3115780097,3487436⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 51983951633 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,13,.progression 18,3100285798,3473307⟩,
  ⟨279,281,13,.progression 18,3414355924,3838861⟩,
  ⟨281,282,13,.progression 18,2836919514,3207347⟩,
  ⟨282,283,12,.progression 18,3336913910,3804931⟩,
  ⟨283,284,12,.progression 18,3095268290,3568317⟩,
  ⟨284,286,11,.progression 18,3156793622,3687976⟩,
  ⟨286,287,11,.progression 18,3467922475,4121956⟩,
  ⟨287,288,11,.progression 18,2961643490,3589155⟩,
  ⟨288,290,11,.progression 18,3334916288,4124378⟩,
  ⟨290,291,10,.progression 18,2632681108,3330092⟩,
  ⟨291,320,10,.progression 18,3507875710,4549873⟩,
  ⟨320,322,10,.progression 18,2912480988,3883335⟩,
  ⟨322,323,10,.progression 18,2929185349,4013875⟩,
  ⟨323,325,10,.progression 18,3467370588,4896545⟩,
  ⟨325,326,9,.progression 18,3369803275,4921794⟩,
  ⟨326,327,9,.progression 18,3161592025,4773736⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 50749793832 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,9,.progression 18,2966656305,4635005⟩,
  ⟨328,330,9,.progression 18,3006268773,4864607⟩,
  ⟨330,331,8,.progression 18,3033020921,5094388⟩,
  ⟨331,332,8,.progression 18,2947645982,5148651⟩,
  ⟨332,334,8,.progression 18,3354636464,6090972⟩,
  ⟨334,335,8,.progression 18,3115337116,5886481⟩,
  ⟨335,336,8,.progression 18,3023339062,5950941⟩,
  ⟨336,340,8,.progression 18,2932707616,6019358⟩,
  ⟨340,341,7,.progression 18,3336774131,7136486⟩,
  ⟨341,345,7,.progression 18,3189670941,7123855⟩,
  ⟨345,349,7,.progression 18,2861390779,6681498⟩,
  ⟨349,352,7,.progression 18,3094354914,7544549⟩,
  ⟨352,384,7,.progression 18,3132173742,7976968⟩,
  ⟨384,389,7,.progression 18,2860108974,7632566⟩,
  ⟨389,394,7,.progression 18,3146832950,8766049⟩,
  ⟨394,398,7,.progression 18,3185949526,9297104⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 49292717674 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,6,.progression 18,3192383007,9745239⟩,
  ⟨402,407,6,.progression 18,3132489712,10023643⟩,
  ⟨407,411,6,.progression 17,2896111020,9692476⟩,
  ⟨411,418,6,.progression 17,3092921266,10825517⟩,
  ⟨418,452,6,.progression 17,2939061208,10740863⟩,
  ⟨452,458,6,.progression 17,3245466365,12408287⟩,
  ⟨458,463,5,.progression 17,2930628960,11721356⟩,
  ⟨463,470,5,.geometry,2991409966,12402002⟩,
  ⟨470,475,5,.geometry,3358581421,13196167⟩,
  ⟨475,482,5,.geometry,3021180243,11256050⟩,
  ⟨482,516,5,.geometry,3071745563,10843519⟩,
  ⟨516,522,5,.geometry,2993859310,10025655⟩,
  ⟨522,528,5,.geometry,3017516397,9580584⟩,
  ⟨528,533,5,.geometry,3319805002,9977468⟩,
  ⟨533,540,5,.geometry,2917862561,8306080⟩,
  ⟨540,546,5,.geometry,2987398845,8057433⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 49277223185 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,5,.geometry,3129935559,7991376⟩,
  ⟨581,589,4,.geometry,3130718647,7575424⟩,
  ⟨589,596,4,.geometry,3059439479,7016653⟩,
  ⟨596,604,4,.geometry,3174670390,6900199⟩,
  ⟨604,611,4,.geometry,3123959631,6440087⟩,
  ⟨611,647,4,.geometry,3000453288,5855320⟩,
  ⟨647,654,4,.geometry,3058905820,5656284⟩,
  ⟨654,662,4,.geometry,3015049730,5282835⟩,
  ⟨662,674,4,.geometry,3207108871,5318025⟩,
  ⟨674,716,4,.geometry,3092269782,4851110⟩,
  ⟨716,728,4,.geometry,3174344912,4709794⟩,
  ⟨728,769,3,.geometry,3121948743,4385999⟩,
  ⟨769,782,3,.geometry,3078832687,4097727⟩,
  ⟨782,795,3,.geometry,3212310773,4051568⟩,
  ⟨795,837,3,.geometry,3115104732,3723663⟩,
  ⟨837,852,3,.geometry,3130552505,3544141⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 49913005754 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,3,.geometry,3139091238,3363762⟩,
  ⟨866,910,3,.geometry,3129405866,3174177⟩,
  ⟨910,924,3,.geometry,3122547625,2997308⟩,
  ⟨924,968,3,.geometry,3230363576,2934282⟩,
  ⟨968,981,3,.geometry,3174768922,2726577⟩,
  ⟨981,1024,2,.geometry,3220356216,2620445⟩,
  ⟨1024,1037,2,.geometry,3115507178,2404444⟩,
  ⟨1037,1051,2,.geometry,3272928576,2392788⟩,
  ⟨1051,1097,2,.geometry,3138542723,2174434⟩,
  ⟨1097,1155,2,.geometry,3120666138,2048539⟩,
  ⟨1155,1182,2,.geometry,3230384193,2007114⟩,
  ⟨1182,1238,1,.geometry,3204486972,1885357⟩,
  ⟨1238,1291,1,.geometry,3229009074,1800568⟩,
  ⟨1291,1345,1,.geometry,3176622410,1677461⟩,
  ⟨1345,1372,1,.geometry,3278127661,1638988⟩,
  ⟨1372,1377,1,.geometry,3209884784,1518305⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 51030057701 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3195377450,1431477⟩,
  ⟨1410,1415,1,.geometry,3279291947,1388904⟩,
  ⟨1415,1420,1,.geometry,3204721577,1284314⟩,
  ⟨1420,1425,1,.geometry,3299142927,1249923⟩,
  ⟨1425,1429,1,.geometry,3232577715,1157808⟩,
  ⟨1429,1433,1,.geometry,3235448778,1094808⟩,
  ⟨1433,1439,0,.geometry,3350576339,1071596⟩,
  ⟨1439,1443,0,.geometry,3361599021,1018646⟩,
  ⟨1443,1476,0,.geometry,3319613549,952387⟩,
  ⟨1476,1480,0,.geometry,3311060681,899537⟩,
  ⟨1480,1485,0,.geometry,3276484526,842409⟩,
  ⟨1485,1490,0,.geometry,3304641128,804620⟩,
  ⟨1490,1495,0,.geometry,3372170596,776442⟩,
  ⟨1495,1499,0,.geometry,3377520027,735572⟩,
  ⟨1499,1539,0,.geometry,3318273259,683155⟩,
  ⟨1539,1544,0,.geometry,3394699047,660871⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 52849251036 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,0,.geometry,3406933399,626607⟩,
  ⟨1549,1554,0,.geometry,3416225826,593528⟩,
  ⟨1554,1600,0,.geometry,3401240746,557753⟩,
  ⟨1600,1605,0,.geometry,3468078701,536871⟩,
  ⟨1605,1610,0,.geometry,3450357301,504030⟩,
  ⟨1610,1615,20,.geometry,3456882090,477320⟩,
  ⟨1615,1666,20,.geometry,3490036914,456344⟩,
  ⟨1666,1671,20,.geometry,3508264039,434256⟩,
  ⟨1671,1676,20,.geometry,3481765452,407822⟩,
  ⟨1676,1729,20,.geometry,3535405600,391840⟩,
  ⟨1729,1734,20,.geometry,3523209723,369335⟩,
  ⟨1734,1739,20,.geometry,3545947630,351438⟩,
  ⟨1739,1795,20,.geometry,3547144911,332322⟩,
  ⟨1795,1800,20,.geometry,3554984646,314688⟩,
  ⟨1800,1856,20,.geometry,3576680224,299000⟩,
  ⟨1856,1857,20,.geometry,185863033,15067⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1026492 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1026492 52555688456 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1857,1861,20,.off,3383076987,0⟩,
  ⟨1861,1920,20,.off,3642715996,0⟩,
  ⟨1920,1925,20,.off,3677050419,0⟩,
  ⟨1925,1985,20,.off,3628781647,0⟩,
  ⟨1985,1991,20,.off,3699963720,0⟩,
  ⟨1991,2051,20,.off,3699173733,0⟩,
  ⟨2051,2058,20,.off,3757733593,0⟩,
  ⟨2058,2122,20,.off,3803139699,0⟩,
  ⟨2122,2180,20,.off,3764943358,0⟩,
  ⟨2180,2184,20,.off,3849933329,0⟩,
  ⟨2184,2244,20,.off,3874623427,0⟩,
  ⟨2244,2306,20,.off,3907646995,0⟩,
  ⟨2306,2369,20,.off,3992629549,0⟩,
  ⟨2369,2433,20,.off,4001568202,0⟩,
  ⟨2433,2497,20,.off,4046980159,0⟩,
  ⟨2497,2561,20,.off,4095083515,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1026492 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1026492 2235223 60825044328 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4128289466,0⟩,
  ⟨2625,2689,19,.off,4175940497,0⟩,
  ⟨2689,2754,19,.off,4206532679,0⟩,
  ⟨2754,2819,19,.off,4235814224,0⟩,
  ⟨2819,2884,19,.off,4271474467,0⟩,
  ⟨2884,3009,19,.off,4272303946,0⟩,
  ⟨3009,3076,19,.off,4328759433,0⟩,
  ⟨3076,3203,19,.off,4393994646,0⟩,
  ⟨3203,3328,19,.off,4414323303,0⟩,
  ⟨3328,3396,19,.off,4437335085,0⟩,
  ⟨3396,3530,19,.off,4511694923,0⟩,
  ⟨3530,3531,19,.off,4534940143,0⟩,
  ⟨3531,3532,19,.off,4623122323,0⟩,
  ⟨3532,3533,19,.off,936878591,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4256715 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 4256715 57471403726 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141256560821 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75174668518) (y := 66081892303) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 214586413518 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73329852697) (y := 141256560821) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 115402562573 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59166895489) (y := 56235667084) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 102733745465 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 51983951633) (y := 50749793832) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 218136308038 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 115402562573) (y := 102733745465) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 432722721556 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 214586413518) (y := 218136308038) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 98569940859 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 49292717674) (y := 49277223185) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 100943063455 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 49913005754) (y := 51030057701) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 199513004314 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 98569940859) (y := 100943063455) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1026492 (atoms : Atoms) : Ideal.Paid params 225653 1026492 105404939492 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1026492)
    (x := 52849251036) (y := 52555688456) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1026492_4256715 (atoms : Atoms) : Ideal.Paid params 1026492 4256715 118296448054 [] :=
  Ideal.Paid.append (o := params) (a := 1026492) (b := 2235223) (c := 4256715)
    (x := 60825044328) (y := 57471403726) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_4256715 (atoms : Atoms) : Ideal.Paid params 225653 4256715 223701387546 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1026492) (c := 4256715)
    (x := 105404939492) (y := 118296448054) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1026492 atoms) (M1026492_4256715 atoms)

private theorem M9948_4256715 (atoms : Atoms) : Ideal.Paid params 9948 4256715 423214391860 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 4256715)
    (x := 199513004314) (y := 223701387546) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_4256715 atoms)

private theorem M53_4256715 (atoms : Atoms) : Ideal.Paid params 53 4256715 855937113416 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 4256715)
    (x := 432722721556) (y := 423214391860) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_4256715 atoms)

private theorem budget : ticks 143565779593 ≤ params.sharpMainLo - ticks 855937113416 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 143565779593 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 855937113416) (amount := 143565779593)
    valid logRange (M53_4256715 atoms) budget

end Ideal.G628
