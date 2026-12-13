import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G584 and Blocks.VerifiedGroups.V584. -/
namespace Ideal.G584

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨200000000000000000,208000000000000000,47,2212243⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1173131360694374008,391440664970274559,7537584590432608138686573⟩,
  ⟨1,5,2272783955868327223,620037903699634373,7001824901406760991574047⟩,
  ⟨2,5,2925281071430140754,701202765990058757,6872503597159142714684817⟩,
  ⟨2,6,5330736280728221631,1101697422718996162,6467219866883124721933746⟩,
  ⟨2,7,8597166968252054732,1616426486105105227,6141607297259657274766220⟩,
  ⟨2,8,12868423618792655999,2254934299491657232,5900389474888693962841340⟩,
  ⟨2,9,18289785217290323459,3024208372959322341,5727056339939920810874432⟩,
  ⟨2,10,24766833952498343195,3917633630130978224,5577155193629520608752969⟩,
  ⟨2,11,32491430123453922000,4943955897364665895,5461474807721874126762884⟩,
  ⟨2,12,41434035905625696041,6100759581556593508,5364290387418257557805160⟩,
  ⟨2,13,51551717724885738086,7385952500061360010,5277672019807135814369248⟩,
  ⟨3,13,86252250334846716885,10766497524317241059,5101274599378402343922479⟩,
  ⟨4,13,150767826824857467660,16312204136653581094,5045704625934953118982405⟩,
  ⟨5,13,258991411362468161887,24577405914160024211,5020090151950898853683575⟩,
  ⟨6,13,437188184032374372263,36687644753811762017,5009088214059754210306481⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨26,27,14,.progression 11,10946859237,252777279⟩,
  ⟨27,28,15,.geometry,0,0⟩,
  ⟨28,29,15,.geometry,0,0⟩,
  ⟨29,31,13,.progression 11,9689489399,202189685⟩,
  ⟨31,32,15,.geometry,0,0⟩,
  ⟨32,33,15,.geometry,0,0⟩,
  ⟨33,35,13,.progression 10,8691076089,165354466⟩,
  ⟨35,66,13,.progression 10,8404978654,155494890⟩,
  ⟨66,67,15,.geometry,0,0⟩,
  ⟨67,70,13,.progression 9,7644022689,130626963⟩,
  ⟨70,72,13,.progression 9,7207783643,117240901⟩,
  ⟨72,75,13,.progression 8,7009992195,111431124⟩,
  ⟨75,76,15,.geometry,0,0⟩,
  ⟨76,79,13,.progression 8,6473573223,96216964⟩,
  ⟨79,80,13,.progression 8,6160533992,87909149⟩,
  ⟨80,81,15,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 89 47 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 47 89 73547550542 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨81,82,13,.progression 7,5741457867,77184222⟩,
  ⟨82,83,15,.geometry,0,0⟩,
  ⟨83,84,13,.progression 7,5266289727,65935161⟩,
  ⟨84,85,13,.progression 6,10017953993,120503947⟩,
  ⟨85,86,13,.progression 6,9461227600,108517178⟩,
  ⟨86,87,13,.progression 6,4521069002,49970399⟩,
  ⟨87,88,15,.geometry,0,0⟩,
  ⟨88,89,15,.geometry,0,0⟩,
  ⟨89,90,13,.progression 5,7922246395,78485429⟩,
  ⟨90,91,13,.progression 5,3729962405,35186700⟩,
  ⟨91,92,13,.progression 5,3675688725,34264523⟩,
  ⟨92,93,13,.progression 5,6816200062,59914828⟩,
  ⟨93,94,13,.progression 4,3256932343,27581025⟩,
  ⟨94,95,13,.progression 4,3138119772,25781318⟩,
  ⟨95,96,13,.progression 4,6020343630,47838451⟩,
  ⟨96,97,12,.progression 4,5685746675,43212887⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 182 89 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 89 182 76027614264 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨97,98,15,.geometry,0,0⟩,
  ⟨98,99,12,.progression 3,10502478430,75236704⟩,
  ⟨99,128,15,.geometry,0,0⟩,
  ⟨128,129,12,.progression 3,2426905328,16312584⟩,
  ⟨129,130,12,.progression 3,6792412713,43270431⟩,
  ⟨130,131,12,.progression 3,6470429972,39742942⟩,
  ⟨131,132,12,.progression 2,2042934496,12027893⟩,
  ⟨132,133,12,.progression 2,3946273319,22580568⟩,
  ⟨133,134,12,.progression 2,5654086643,31174950⟩,
  ⟨134,135,12,.progression 2,3640948234,19527650⟩,
  ⟨135,136,12,.progression 1,1752527583,9117711⟩,
  ⟨136,137,12,.progression 1,6590516002,32659845⟩,
  ⟨137,138,12,.progression 1,1554227688,7364874⟩,
  ⟨138,139,12,.progression 1,4484705675,20645245⟩,
  ⟨139,140,12,.progression 1,4296364346,19174891⟩,
  ⟨140,141,12,.progression 0,4087839503,17608214⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 388 182 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 182 388 64609094434 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨141,142,12,.progression 0,3911780998,16257525⟩,
  ⟨142,143,12,.progression 0,3721152563,14864542⟩,
  ⟨143,144,12,.progression 0,4736716184,18256227⟩,
  ⟨144,145,12,.progression 0,5631757095,20908016⟩,
  ⟨145,146,12,.progression 0,3199985436,11422358⟩,
  ⟨146,147,12,.progression 0,3088544854,10757320⟩,
  ⟨147,148,12,.progression 0,2947836341,9951967⟩,
  ⟨148,149,12,.progression 18,2806651135,9125873⟩,
  ⟨149,150,11,.progression 18,4489385001,14133032⟩,
  ⟨150,151,11,.progression 18,5127116401,15544279⟩,
  ⟨151,152,11,.progression 18,4052981959,11820524⟩,
  ⟨152,153,11,.progression 18,3889305885,11016099⟩,
  ⟨153,154,11,.progression 18,2962746053,8115972⟩,
  ⟨154,155,11,.progression 18,4229138700,11216963⟩,
  ⟨155,156,11,.progression 18,2709297498,7009921⟩,
  ⟨156,157,11,.progression 18,4490843773,11255657⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 835 388 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 388 835 62196896151 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨157,158,11,.progression 18,3070555456,7513486⟩,
  ⟨158,159,11,.progression 18,3536378901,8472186⟩,
  ⟨159,160,11,.progression 18,3365383247,7875148⟩,
  ⟨160,161,11,.progression 18,3743264560,8581316⟩,
  ⟨161,162,11,.progression 17,4586540719,10271465⟩,
  ⟨162,163,11,.progression 17,3882261157,8422164⟩,
  ⟨163,192,11,.progression 17,2787482644,5886470⟩,
  ⟨192,193,11,.progression 17,3540600594,7268569⟩,
  ⟨193,194,11,.progression 17,3385357449,6782109⟩,
  ⟨194,195,11,.progression 17,3666507220,7203801⟩,
  ⟨195,196,11,.progression 17,2316542335,4438752⟩,
  ⟨196,197,11,.progression 17,5144638278,9655531⟩,
  ⟨197,198,11,.progression 17,3155024514,5818564⟩,
  ⟨198,199,11,.progression 17,4358939791,7923804⟩,
  ⟨199,200,11,.progression 17,3188585850,5717268⟩,
  ⟨200,201,11,.progression 17,3056985976,5430413⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1811 835 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 835 1811 56902309737 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨201,202,11,.progression 17,3208799497,5654735⟩,
  ⟨202,256,11,.progression 17,3069770633,5381734⟩,
  ⟨256,257,11,.progression 16,4001587033,6946915⟩,
  ⟨257,258,11,.progression 16,2815267250,4804095⟩,
  ⟨258,260,11,.progression 16,3655187221,6126200⟩,
  ⟨260,261,11,.progression 16,3958957643,6541110⟩,
  ⟨261,262,11,.progression 16,2896444656,4729822⟩,
  ⟨262,264,11,.progression 16,2979298604,4817885⟩,
  ⟨264,265,11,.progression 16,4690165253,7533077⟩,
  ⟨265,266,10,.progression 16,2919499592,4666891⟩,
  ⟨266,267,10,.progression 16,3347111311,5347799⟩,
  ⟨267,269,10,.progression 16,2662351569,4262574⟩,
  ⟨269,270,10,.progression 16,3573934675,5745692⟩,
  ⟨270,271,10,.progression 16,3568833807,5779477⟩,
  ⟨271,273,10,.progression 16,3421632047,5589304⟩,
  ⟨273,274,10,.progression 16,3561226155,5888389⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3942 1811 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1811 3942 54419882645 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨274,275,10,.progression 16,3263221665,5471457⟩,
  ⟨275,277,9,.progression 16,3260410698,5554125⟩,
  ⟨277,278,9,.progression 16,3242795668,5632489⟩,
  ⟨278,279,9,.progression 16,3225721898,5720540⟩,
  ⟨279,281,9,.progression 16,3551347516,6451421⟩,
  ⟨281,282,9,.progression 16,2949838040,5486721⟩,
  ⟨282,283,8,.progression 16,3466208933,6630019⟩,
  ⟨283,284,8,.progression 16,3214004176,6322937⟩,
  ⟨284,286,8,.progression 16,3278325851,6638615⟩,
  ⟨286,287,8,.progression 16,3603575367,7542385⟩,
  ⟨287,288,8,.progression 16,3079397532,6669473⟩,
  ⟨288,290,7,.progression 16,3469480398,7770175⟩,
  ⟨290,291,7,.progression 16,2739001087,6355768⟩,
  ⟨291,320,7,.progression 16,3650721550,8792711⟩,
  ⟨320,322,7,.progression 16,3032138428,7595126⟩,
  ⟨322,323,7,.progression 16,3050568993,7933039⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 8595 3942 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3942 8595 52183324801 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨323,325,7,.progression 16,3612403227,9776871⟩,
  ⟨325,326,7,.progression 16,3513494902,9925939⟩,
  ⟨326,327,7,.progression 16,3300387958,9710769⟩,
  ⟨327,328,6,.progression 16,3100674016,9503528⟩,
  ⟨328,330,6,.progression 16,3142221580,10047266⟩,
  ⟨330,331,6,.progression 16,3170365594,10595127⟩,
  ⟨331,332,6,.progression 16,3084035997,10776485⟩,
  ⟨332,334,6,.progression 16,3513214485,12821265⟩,
  ⟨334,335,6,.progression 16,3265892659,12456005⟩,
  ⟨335,336,5,.progression 16,3172477033,12653530⟩,
  ⟨336,340,5,.progression 16,3076325064,12856288⟩,
  ⟨340,341,5,.progression 16,3499217078,15302645⟩,
  ⟨341,345,5,.progression 16,3347146365,15331795⟩,
  ⟨345,349,5,.progression 15,3004754205,14409577⟩,
  ⟨349,352,5,.progression 15,3251672094,16281253⟩,
  ⟨352,384,5,.progression 15,3293830118,17224671⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 18749 8595 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 8595 18749 52547785389 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨384,389,5,.progression 15,3010183159,16490726⟩,
  ⟨389,394,5,.progression 15,3314536489,18949209⟩,
  ⟨394,398,5,.geometry,3358683849,18984767⟩,
  ⟨398,402,5,.geometry,3368698571,18029419⟩,
  ⟨402,407,4,.geometry,3308629397,16767958⟩,
  ⟨407,411,4,.geometry,3059972960,14727804⟩,
  ⟨411,418,4,.geometry,3269106997,14901201⟩,
  ⟨418,452,4,.geometry,3107613310,13442265⟩,
  ⟨452,458,4,.geometry,3432948504,14058060⟩,
  ⟨458,463,4,.geometry,3101669483,12026376⟩,
  ⟨463,470,4,.geometry,3171861048,11650703⟩,
  ⟨470,475,4,.geometry,3568224583,12396759⟩,
  ⟨475,482,4,.geometry,3216288084,10574172⟩,
  ⟨482,516,4,.geometry,3277121578,10186631⟩,
  ⟨516,522,3,.geometry,3198738536,9418313⟩,
  ⟨522,528,3,.geometry,3223520420,9000203⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 40917 18749 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 18749 40917 52209401534 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨528,533,3,.geometry,3545867612,9373045⟩,
  ⟨533,540,3,.geometry,3116035586,7802908⟩,
  ⟨540,546,3,.geometry,3189749770,7569323⟩,
  ⟨546,581,3,.geometry,3341343135,7507268⟩,
  ⟨581,589,3,.geometry,3345939275,7116514⟩,
  ⟨589,596,3,.geometry,3275530898,6591593⟩,
  ⟨596,604,3,.geometry,3405137237,6482193⟩,
  ⟨604,611,3,.geometry,3357020822,6049954⟩,
  ⟨611,647,2,.geometry,3223358887,5500612⟩,
  ⟨647,654,2,.geometry,3283295431,5313633⟩,
  ⟨654,662,2,.geometry,3233308017,4962808⟩,
  ⟨662,674,2,.geometry,3435990027,4995865⟩,
  ⟨674,716,2,.geometry,3309667211,4557235⟩,
  ⟨716,728,2,.geometry,3394005420,4424481⟩,
  ⟨728,769,1,.geometry,3336454115,4120301⟩,
  ⟨769,782,1,.geometry,3291888104,3849492⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 89305 40917 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 40917 89305 53180808772 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨782,795,1,.geometry,3436235906,3806129⟩,
  ⟨795,837,1,.geometry,3333897305,3498088⟩,
  ⟨837,852,1,.geometry,3352168471,3329441⟩,
  ⟨852,866,1,.geometry,3363142330,3159989⟩,
  ⟨866,910,1,.geometry,3354658596,2981889⟩,
  ⟨910,924,1,.geometry,3349273277,2815735⟩,
  ⟨924,968,1,.geometry,3467027899,2756527⟩,
  ⟨968,981,1,.geometry,3409541148,2561405⟩,
  ⟨981,1024,1,.geometry,3468968033,2461702⟩,
  ⟨1024,1037,0,.geometry,3366077338,2258786⟩,
  ⟨1037,1051,0,.geometry,3537437112,2247836⟩,
  ⟨1051,1097,0,.geometry,3393457022,2042710⟩,
  ⟨1097,1155,0,.geometry,3375442543,1924442⟩,
  ⟨1155,1182,0,.geometry,3495560383,1885526⟩,
  ⟨1182,1238,0,.geometry,3469269002,1771145⟩,
  ⟨1238,1291,0,.geometry,3500383634,1691492⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 194929 89305 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 89305 194929 54713732841 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1291,1345,0,.geometry,3448326145,1575843⟩,
  ⟨1345,1372,0,.geometry,3563594267,1539700⟩,
  ⟨1372,1377,0,.geometry,3494638662,1426329⟩,
  ⟨1377,1410,0,.geometry,3484128036,1344761⟩,
  ⟨1410,1415,0,.geometry,3581416053,1304767⟩,
  ⟨1415,1420,0,.geometry,3505738990,1206513⟩,
  ⟨1420,1425,0,.geometry,3615255865,1174204⟩,
  ⟨1425,1429,0,.geometry,3548607203,1087670⟩,
  ⟨1429,1433,18,.geometry,3549444121,1028487⟩,
  ⟨1433,1439,18,.geometry,3668975741,1006681⟩,
  ⟨1439,1443,18,.geometry,3683701350,956938⟩,
  ⟨1443,1476,18,.geometry,3640453012,894693⟩,
  ⟨1476,1480,18,.geometry,3633921269,845045⟩,
  ⟨1480,1485,18,.geometry,3598928396,791378⟩,
  ⟨1485,1490,18,.geometry,3632906260,755878⟩,
  ⟨1490,1495,18,.geometry,3710450739,729407⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 425493 194929 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 194929 425493 57378154403 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1495,1499,18,.geometry,3719750612,691013⟩,
  ⟨1499,1539,18,.geometry,3658003432,641771⟩,
  ⟨1539,1544,18,.geometry,3745935411,620837⟩,
  ⟨1544,1549,18,.geometry,3763309984,588649⟩,
  ⟨1549,1554,18,.geometry,3777588867,557574⟩,
  ⟨1554,1600,18,.geometry,3765195226,523966⟩,
  ⟨1600,1604,18,.geometry,3016177048,398154⟩,
  ⟨1604,1605,18,.off,826762285,0⟩,
  ⟨1605,1610,18,.off,3828417709,0⟩,
  ⟨1610,1615,18,.off,3850527065,0⟩,
  ⟨1615,1666,18,.off,3909804595,0⟩,
  ⟨1666,1671,18,.off,3953630504,0⟩,
  ⟨1671,1676,18,.off,3947985082,0⟩,
  ⟨1676,1729,18,.off,4034257394,0⟩,
  ⟨1729,1734,18,.off,4046747894,0⟩,
  ⟨1734,1739,18,.off,4100509101,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 884559 425493 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 425493 884559 57948624173 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1739,1795,18,.off,4130504297,0⟩,
  ⟨1795,1800,18,.off,4169431144,0⟩,
  ⟨1800,1856,18,.off,4226019328,0⟩,
  ⟨1856,1861,17,.off,4239959977,0⟩,
  ⟨1861,1920,17,.off,4329802577,0⟩,
  ⟨1920,1925,17,.off,4373137266,0⟩,
  ⟨1925,1985,17,.off,4318290921,0⟩,
  ⟨1985,1991,17,.off,4405709246,0⟩,
  ⟨1991,2051,17,.off,4407580038,0⟩,
  ⟨2051,2058,17,.off,4480300645,0⟩,
  ⟨2058,2122,17,.off,4537522789,0⟩,
  ⟨2122,2180,17,.off,4495090665,0⟩,
  ⟨2180,2184,17,.off,4599879202,0⟩,
  ⟨2184,2244,17,.off,4632814422,0⟩,
  ⟨2244,2306,17,.off,4675864779,0⟩,
  ⟨2306,2369,17,.off,4781290612,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1930871 884559 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 884559 1930871 70803197908 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2369,2433,17,.off,4795851921,0⟩,
  ⟨2433,2497,17,.off,4854263622,0⟩,
  ⟨2497,3526,17,.off,3880652787,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 2212243 1930871 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 1930871 2212243 13530768330 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M89_388 (atoms : Atoms) : Ideal.Paid params 89 388 140636708698 [] :=
  Ideal.Paid.append (o := params) (a := 89) (b := 182) (c := 388)
    (x := 76027614264) (y := 64609094434) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M47_388 (atoms : Atoms) : Ideal.Paid params 47 388 214184259240 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 89) (c := 388)
    (x := 73547550542) (y := 140636708698) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M89_388 atoms)

private theorem M388_1811 (atoms : Atoms) : Ideal.Paid params 388 1811 119099205888 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 835) (c := 1811)
    (x := 62196896151) (y := 56902309737) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1811_8595 (atoms : Atoms) : Ideal.Paid params 1811 8595 106603207446 [] :=
  Ideal.Paid.append (o := params) (a := 1811) (b := 3942) (c := 8595)
    (x := 54419882645) (y := 52183324801) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M388_8595 (atoms : Atoms) : Ideal.Paid params 388 8595 225702413334 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 1811) (c := 8595)
    (x := 119099205888) (y := 106603207446) (xs := []) (ys := [])
    (by decide) (by decide) (M388_1811 atoms) (M1811_8595 atoms)

private theorem M47_8595 (atoms : Atoms) : Ideal.Paid params 47 8595 439886672574 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 388) (c := 8595)
    (x := 214184259240) (y := 225702413334) (xs := []) (ys := [])
    (by decide) (by decide) (M47_388 atoms) (M388_8595 atoms)

private theorem M8595_40917 (atoms : Atoms) : Ideal.Paid params 8595 40917 104757186923 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 18749) (c := 40917)
    (x := 52547785389) (y := 52209401534) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M40917_194929 (atoms : Atoms) : Ideal.Paid params 40917 194929 107894541613 [] :=
  Ideal.Paid.append (o := params) (a := 40917) (b := 89305) (c := 194929)
    (x := 53180808772) (y := 54713732841) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M8595_194929 (atoms : Atoms) : Ideal.Paid params 8595 194929 212651728536 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 40917) (c := 194929)
    (x := 104757186923) (y := 107894541613) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_40917 atoms) (M40917_194929 atoms)

private theorem M194929_884559 (atoms : Atoms) : Ideal.Paid params 194929 884559 115326778576 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 425493) (c := 884559)
    (x := 57378154403) (y := 57948624173) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M884559_2212243 (atoms : Atoms) : Ideal.Paid params 884559 2212243 84333966238 [] :=
  Ideal.Paid.append (o := params) (a := 884559) (b := 1930871) (c := 2212243)
    (x := 70803197908) (y := 13530768330) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M194929_2212243 (atoms : Atoms) : Ideal.Paid params 194929 2212243 199660744814 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 884559) (c := 2212243)
    (x := 115326778576) (y := 84333966238) (xs := []) (ys := [])
    (by decide) (by decide) (M194929_884559 atoms) (M884559_2212243 atoms)

private theorem M8595_2212243 (atoms : Atoms) : Ideal.Paid params 8595 2212243 412312473350 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 194929) (c := 2212243)
    (x := 212651728536) (y := 199660744814) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_194929 atoms) (M194929_2212243 atoms)

private theorem M47_2212243 (atoms : Atoms) : Ideal.Paid params 47 2212243 852199145924 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 8595) (c := 2212243)
    (x := 439886672574) (y := 412312473350) (xs := []) (ys := [])
    (by decide) (by decide) (M47_8595 atoms) (M8595_2212243 atoms)

private theorem budget : ticks 147288536316 ≤ params.sharpMainLo - ticks 852199145924 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 147288536316 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 852199145924) (amount := 147288536316)
    valid logRange (M47_2212243 atoms) budget

end Ideal.G584
