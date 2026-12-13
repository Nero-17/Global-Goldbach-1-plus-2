import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G590 and Blocks.VerifiedGroups.V590. -/
namespace Ideal.G590

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨253063803699200000,263186355847168000,47,2212243⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1042909489406082353,347989326019862373,7537584586340099325780149⟩,
  ⟨1,5,2020496626741424446,551211438984217696,7001824897605141285467345⟩,
  ⟨2,5,2600564182263685801,623366706059202282,6872503593427737620564254⟩,
  ⟨2,6,4739005073896080174,979404997789169740,6467219863371767206448317⟩,
  ⟨2,7,7642850016225645051,1436997261138122623,6141607293925090121603035⟩,
  ⟨2,8,11439981562958872465,2004628382589633992,5900389471685095298593861⟩,
  ⟨2,9,16259552199153939130,2688510233165622469,5727056336830432849311066⟩,
  ⟨2,10,22017624831835856781,3482762034050684392,5577155190601421022335503⟩,
  ⟨2,11,28884762564396128236,4395158793035726095,5461474804756582856872754⟩,
  ⟨2,12,36834706375415589275,5423553056646054072,5364290384505732275718946⟩,
  ⟨2,13,45829288470893125653,6566084882127026690,5277672016941639713654747⟩,
  ⟨3,13,76677935213400163875,9571377100961615532,5101274596608680690448658⟩,
  ⟨4,13,134032047152390583889,14501490088781536926,5045704623195403014938219⟩,
  ⟨5,13,230242418784460549187,21849224377427940756,5020090149225256051011603⟩,
  ⟨6,13,388658699442806032975,32615182615491917204,5009088211340084876620278⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨26,27,14,.progression 11,10940472410,250909572⟩,
  ⟨27,28,15,.geometry,0,0⟩,
  ⟨28,29,15,.geometry,0,0⟩,
  ⟨29,31,14,.progression 11,9684428556,200292340⟩,
  ⟨31,32,15,.geometry,0,0⟩,
  ⟨32,33,15,.geometry,0,0⟩,
  ⟨33,35,13,.progression 10,8687107899,164119355⟩,
  ⟨35,66,13,.progression 10,8401000615,154254098⟩,
  ⟨66,67,15,.geometry,0,0⟩,
  ⟨67,70,13,.progression 10,7640017791,129494743⟩,
  ⟨70,72,13,.progression 9,7203762389,116207735⟩,
  ⟨72,75,13,.progression 9,7005962812,110424097⟩,
  ⟨75,76,15,.geometry,0,0⟩,
  ⟨76,79,13,.progression 8,6469521345,95379744⟩,
  ⟨79,80,13,.progression 8,6156468054,87066387⟩,
  ⟨80,81,15,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 89 47 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 47 89 73496889942 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨81,82,13,.progression 7,5737371823,76521044⟩,
  ⟨82,83,15,.geometry,0,0⟩,
  ⟨83,84,13,.progression 7,5262179353,65264362⟩,
  ⟨84,85,13,.progression 7,10009704876,119181149⟩,
  ⟨85,86,13,.progression 6,9452946493,107485303⟩,
  ⟨86,87,13,.progression 6,4516915697,49451372⟩,
  ⟨87,88,15,.geometry,0,0⟩,
  ⟨88,89,15,.geometry,0,0⟩,
  ⟨89,90,13,.progression 5,7913865144,77715022⟩,
  ⟨90,91,13,.progression 5,3725755012,34798450⟩,
  ⟨91,92,13,.progression 5,3671476996,33875512⟩,
  ⟨92,93,13,.progression 5,6807734453,59129126⟩,
  ⟨93,94,13,.progression 5,3252686770,27271123⟩,
  ⟨94,95,13,.progression 4,3133863672,25503649⟩,
  ⟨95,96,13,.progression 4,6011807833,47280053⟩,
  ⟨96,97,13,.progression 4,5678735461,42650341⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 182 89 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 89 182 75941170089 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨97,98,15,.geometry,0,0⟩,
  ⟨98,99,12,.progression 4,10491984243,74125132⟩,
  ⟨99,128,15,.geometry,0,0⟩,
  ⟨128,129,12,.progression 3,2424267107,16122810⟩,
  ⟨129,130,12,.progression 3,6784459515,42695936⟩,
  ⟨130,131,12,.progression 3,6462449750,39164829⟩,
  ⟨131,132,12,.progression 3,2040264362,11869653⟩,
  ⟨132,133,12,.progression 2,3940920026,22342824⟩,
  ⟨133,134,12,.progression 2,5646031085,30816150⟩,
  ⟨134,135,12,.progression 2,3635564926,19287350⟩,
  ⟨135,136,12,.progression 2,1749828845,9003050⟩,
  ⟨136,137,12,.progression 1,6579675147,32243208⟩,
  ⟨137,138,12,.progression 1,1551506640,7259896⟩,
  ⟨138,139,12,.progression 1,4476520733,20328668⟩,
  ⟨139,140,12,.progression 1,4288155381,18856501⟩,
  ⟨140,141,12,.progression 1,4079602723,17303118⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 388 182 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 182 388 64512649608 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨141,142,12,.progression 1,3903519549,16053511⟩,
  ⟨142,143,12,.progression 0,3712863147,14668415⟩,
  ⟨143,144,12,.progression 0,4725628962,17993070⟩,
  ⟨144,145,12,.progression 0,5617851290,20576836⟩,
  ⟨145,146,12,.progression 0,3191611455,11222193⟩,
  ⟨146,147,12,.progression 0,3080150849,10556200⟩,
  ⟨147,148,12,.progression 0,2939416107,9749595⟩,
  ⟨148,149,12,.progression 0,2798203249,8980214⟩,
  ⟨149,150,12,.progression 18,4477073739,13943159⟩,
  ⟨150,151,12,.progression 18,5115294121,15314874⟩,
  ⟨151,152,11,.progression 18,4044336784,11627967⟩,
  ⟨152,153,11,.progression 18,3880635360,10822459⟩,
  ⟨153,154,11,.progression 18,2955785539,7960029⟩,
  ⟨154,155,11,.progression 18,4218661308,10981482⟩,
  ⟨155,156,11,.progression 18,2702292922,6852094⟩,
  ⟨156,157,11,.progression 18,4478538943,10977454⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 835 388 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 388 835 62040142876 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨157,158,11,.progression 18,3061739281,7313614⟩,
  ⟨158,159,11,.progression 18,3525769004,8231035⟩,
  ⟨159,160,11,.progression 18,3354736544,7632422⟩,
  ⟨160,161,11,.progression 18,3730801969,8296360⟩,
  ⟨161,162,11,.progression 18,4570463605,9952732⟩,
  ⟨162,163,11,.progression 17,3867921714,8236271⟩,
  ⟨163,192,11,.progression 17,2776695476,5746213⟩,
  ⟨192,193,11,.progression 17,3526169267,7080314⟩,
  ⟨193,194,11,.progression 17,3370881270,6592701⟩,
  ⟨194,195,11,.progression 17,3650178702,6989618⟩,
  ⟨195,196,11,.progression 17,2305616215,4294923⟩,
  ⟨196,197,11,.progression 17,5119056966,9317693⟩,
  ⟨197,198,11,.progression 17,3138525916,5600007⟩,
  ⟨198,199,11,.progression 17,4335035349,7606231⟩,
  ⟨199,200,11,.progression 17,3170134108,5471343⟩,
  ⟨200,201,11,.progression 17,3038480637,5183109⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1811 835 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 835 1811 56655750609 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨201,202,11,.progression 17,3188377962,5381012⟩,
  ⟨202,256,11,.progression 17,3049286793,5106408⟩,
  ⟨256,257,11,.progression 17,3973567844,6617401⟩,
  ⟨257,258,11,.progression 16,2794661140,4627533⟩,
  ⟨258,260,11,.progression 16,3626992964,5883804⟩,
  ⟨260,261,11,.progression 16,3926904257,6264682⟩,
  ⟨261,262,11,.progression 16,2871858410,4517152⟩,
  ⟨262,264,11,.progression 16,2952737140,4587415⟩,
  ⟨264,265,11,.progression 16,4646399801,7152239⟩,
  ⟨265,266,11,.progression 16,2891242450,4416942⟩,
  ⟨266,267,11,.progression 16,3318639845,5046061⟩,
  ⟨267,269,11,.progression 16,2643049082,4009591⟩,
  ⟨269,270,10,.progression 16,3547961764,5389569⟩,
  ⟨270,271,10,.progression 16,3541530783,5404062⟩,
  ⟨271,273,10,.progression 16,3394246729,5211830⟩,
  ⟨273,274,10,.progression 16,3531250661,5474084⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3942 1811 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1811 3942 53983797410 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨274,275,10,.progression 16,3234402834,5072105⟩,
  ⟨275,277,10,.progression 16,3231218326,5135081⟩,
  ⟨277,278,10,.progression 16,3214935502,5193420⟩,
  ⟨278,279,9,.progression 16,3198887505,5261331⟩,
  ⟨279,281,9,.progression 16,3520280787,5918415⟩,
  ⟨281,282,9,.progression 16,2922831606,5022301⟩,
  ⟨282,283,9,.progression 16,3435891272,6055142⟩,
  ⟨283,284,9,.progression 16,3187277778,5763009⟩,
  ⟨284,286,8,.progression 16,3250685280,6039419⟩,
  ⟨286,287,8,.progression 16,3571641011,6848445⟩,
  ⟨287,288,8,.progression 16,3050730636,6045064⟩,
  ⟨288,290,8,.progression 16,3435800273,7031670⟩,
  ⟨290,291,8,.progression 16,2713860726,5743275⟩,
  ⟨291,320,8,.progression 16,3619272173,7934341⟩,
  ⟨320,322,7,.progression 16,3005511448,6844609⟩,
  ⟨322,323,7,.progression 16,3022525177,7140963⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 8595 3942 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3942 8595 51712800924 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨323,325,7,.progression 16,3577571530,8790979⟩,
  ⟨325,326,7,.progression 16,3477874082,8915459⟩,
  ⟨326,327,7,.progression 16,3265329850,8714194⟩,
  ⟨327,328,7,.progression 16,3066279819,8521093⟩,
  ⟨328,330,7,.progression 16,3109629625,9001739⟩,
  ⟨330,331,7,.progression 16,3139947157,9485728⟩,
  ⟨331,332,6,.progression 16,3054004549,9641726⟩,
  ⟨332,334,6,.progression 16,3477376264,11464498⟩,
  ⟨334,335,6,.progression 16,3230984225,11131901⟩,
  ⟨335,336,6,.progression 16,3137272594,11302842⟩,
  ⟨336,340,6,.progression 16,3044968313,11478746⟩,
  ⟨340,341,6,.progression 16,3466752183,13657512⟩,
  ⟨341,345,5,.progression 16,3315590275,13678456⟩,
  ⟨345,349,5,.progression 16,2975026639,12868419⟩,
  ⟨349,352,5,.progression 15,3217979732,14558760⟩,
  ⟨352,384,5,.progression 15,3258091140,15394142⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 18749 8595 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 8595 18749 51993284171 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨384,389,5,.progression 15,2975885578,14730564⟩,
  ⟨389,394,5,.progression 15,3275054157,16919343⟩,
  ⟨394,398,5,.progression 15,3316721086,17945793⟩,
  ⟨398,402,5,.geometry,3324638485,18135817⟩,
  ⟨402,407,5,.geometry,3267506988,16866912⟩,
  ⟨407,411,5,.geometry,3025763701,14814718⟩,
  ⟨411,418,4,.geometry,3234677253,14989138⟩,
  ⟨418,452,4,.geometry,3073356430,13521593⟩,
  ⟨452,458,4,.geometry,3393273935,14141022⟩,
  ⟨458,463,4,.geometry,3064112120,12097348⟩,
  ⟨463,470,4,.geometry,3131657031,11719458⟩,
  ⟨470,475,4,.geometry,3520842556,12469916⟩,
  ⟨475,482,4,.geometry,3171587957,10636574⟩,
  ⟨482,516,4,.geometry,3229443519,10246746⟩,
  ⟨516,522,4,.geometry,3152285467,9473894⟩,
  ⟨522,528,4,.geometry,3182191251,9053316⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 40917 18749 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 18749 40917 51556759666 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨528,533,3,.geometry,3506673701,9428359⟩,
  ⟨533,540,3,.geometry,3079947027,7848955⟩,
  ⟨540,546,3,.geometry,3151072094,7613992⟩,
  ⟨546,581,3,.geometry,3298912727,7551571⟩,
  ⟨581,589,3,.geometry,3301459230,7158511⟩,
  ⟨589,596,3,.geometry,3229950266,6630492⟩,
  ⟨596,604,3,.geometry,3355556496,6520447⟩,
  ⟨604,611,3,.geometry,3305934832,6085657⟩,
  ⟨611,647,3,.geometry,3179346149,5533073⟩,
  ⟨647,654,3,.geometry,3245554983,5344991⟩,
  ⟨654,662,2,.geometry,3198766466,4992095⟩,
  ⟨662,674,2,.geometry,3397514127,5025347⟩,
  ⟨674,716,2,.geometry,3270828631,4584129⟩,
  ⟨716,728,2,.geometry,3352277222,4450591⟩,
  ⟨728,769,2,.geometry,3293954136,4144616⟩,
  ⟨769,782,2,.geometry,3250828826,3872209⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 89305 40917 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 40917 89305 52515361948 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨782,795,2,.geometry,3394314434,3828590⟩,
  ⟨795,837,1,.geometry,3291700007,3518731⟩,
  ⟨837,852,1,.geometry,3307744575,3349090⟩,
  ⟨852,866,1,.geometry,3316477465,3178637⟩,
  ⟨866,910,1,.geometry,3305950537,2999487⟩,
  ⟨910,924,1,.geometry,3298404576,2832351⟩,
  ⟨924,968,1,.geometry,3411974963,2772794⟩,
  ⟨968,981,1,.geometry,3352931921,2576521⟩,
  ⟨981,1024,1,.geometry,3408769553,2476229⟩,
  ⟨1024,1037,1,.geometry,3307040690,2272116⟩,
  ⟨1037,1051,1,.geometry,3484474028,2261101⟩,
  ⟨1051,1097,1,.geometry,3351617444,2054765⟩,
  ⟨1097,1155,0,.geometry,3332928679,1935798⟩,
  ⟨1155,1182,0,.geometry,3449439633,1896653⟩,
  ⟨1182,1238,0,.geometry,3421358237,1781597⟩,
  ⟨1238,1291,0,.geometry,3449817427,1701474⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 194929 89305 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 89305 194929 53926380103 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1291,1345,0,.geometry,3396209620,1585142⟩,
  ⟨1345,1372,0,.geometry,3507268075,1548786⟩,
  ⟨1372,1377,0,.geometry,3436867268,1434746⟩,
  ⟨1377,1410,0,.geometry,3423974344,1352696⟩,
  ⟨1410,1415,0,.geometry,3516787011,1312466⟩,
  ⟨1415,1420,0,.geometry,3439698834,1213633⟩,
  ⟨1420,1425,0,.geometry,3544159206,1181134⟩,
  ⟨1425,1429,0,.geometry,3475801775,1094089⟩,
  ⟨1429,1433,0,.geometry,3482181152,1034556⟩,
  ⟨1433,1439,0,.geometry,3612281416,1012622⟩,
  ⟨1439,1443,18,.geometry,3635502821,962585⟩,
  ⟨1443,1476,18,.geometry,3590572359,899973⟩,
  ⟨1476,1480,18,.geometry,3581815354,850031⟩,
  ⟨1480,1485,18,.geometry,3544927321,796048⟩,
  ⟨1485,1490,18,.geometry,3575926011,760338⟩,
  ⟨1490,1495,18,.geometry,3649582653,733711⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 425493 194929 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 194929 425493 56431327776 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1495,1499,18,.geometry,3655977950,695091⟩,
  ⟨1499,1539,18,.geometry,3592471685,645558⟩,
  ⟨1539,1544,18,.geometry,3675873372,624501⟩,
  ⟨1544,1549,18,.geometry,3689820103,592123⟩,
  ⟨1549,1554,18,.geometry,3700612390,560864⟩,
  ⟨1554,1600,18,.geometry,3685141703,527058⟩,
  ⟨1600,1605,18,.geometry,3758360324,507325⟩,
  ⟨1605,1610,18,.geometry,3739985574,476291⟩,
  ⟨1610,1612,18,.geometry,1463105641,178678⟩,
  ⟨1612,1615,18,.off,2293884989,0⟩,
  ⟨1615,1666,18,.off,3811816222,0⟩,
  ⟨1666,1671,18,.off,3850502877,0⟩,
  ⟨1671,1676,18,.off,3840848640,0⟩,
  ⟨1676,1729,18,.off,3920438988,0⟩,
  ⟨1729,1734,18,.off,3928101371,0⟩,
  ⟨1734,1739,18,.off,3975631501,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 884559 425493 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 425493 884559 56587380819 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1739,1795,18,.off,3999928161,0⟩,
  ⟨1795,1800,18,.off,4032675346,0⟩,
  ⟨1800,1856,18,.off,4082271966,0⟩,
  ⟨1856,1861,18,.off,4099233789,0⟩,
  ⟨1861,1920,18,.off,4210915803,0⟩,
  ⟨1920,1925,17,.off,4278422271,0⟩,
  ⟨1925,1985,17,.off,4220802607,0⟩,
  ⟨1985,1991,17,.off,4302067075,0⟩,
  ⟨1991,2051,17,.off,4299573350,0⟩,
  ⟨2051,2058,17,.off,4365999998,0⟩,
  ⟨2058,2122,17,.off,4417054543,0⟩,
  ⟨2122,2180,17,.off,4370974371,0⟩,
  ⟨2180,2184,17,.off,4467844853,0⟩,
  ⟨2184,2244,17,.off,4494647820,0⟩,
  ⟨2244,2306,17,.off,4531052101,0⟩,
  ⟨2306,2369,17,.off,4627613268,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1930871 884559 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 884559 1930871 68801077322 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2369,2433,17,.off,4635947447,0⟩,
  ⟨2433,2497,17,.off,4686482520,0⟩,
  ⟨2497,3526,17,.off,3742191625,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 2212243 1930871 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 1930871 2212243 13064621592 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M89_388 (atoms : Atoms) : Ideal.Paid params 89 388 140453819697 [] :=
  Ideal.Paid.append (o := params) (a := 89) (b := 182) (c := 388)
    (x := 75941170089) (y := 64512649608) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M47_388 (atoms : Atoms) : Ideal.Paid params 47 388 213950709639 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 89) (c := 388)
    (x := 73496889942) (y := 140453819697) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M89_388 atoms)

private theorem M388_1811 (atoms : Atoms) : Ideal.Paid params 388 1811 118695893485 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 835) (c := 1811)
    (x := 62040142876) (y := 56655750609) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1811_8595 (atoms : Atoms) : Ideal.Paid params 1811 8595 105696598334 [] :=
  Ideal.Paid.append (o := params) (a := 1811) (b := 3942) (c := 8595)
    (x := 53983797410) (y := 51712800924) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M388_8595 (atoms : Atoms) : Ideal.Paid params 388 8595 224392491819 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 1811) (c := 8595)
    (x := 118695893485) (y := 105696598334) (xs := []) (ys := [])
    (by decide) (by decide) (M388_1811 atoms) (M1811_8595 atoms)

private theorem M47_8595 (atoms : Atoms) : Ideal.Paid params 47 8595 438343201458 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 388) (c := 8595)
    (x := 213950709639) (y := 224392491819) (xs := []) (ys := [])
    (by decide) (by decide) (M47_388 atoms) (M388_8595 atoms)

private theorem M8595_40917 (atoms : Atoms) : Ideal.Paid params 8595 40917 103550043837 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 18749) (c := 40917)
    (x := 51993284171) (y := 51556759666) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M40917_194929 (atoms : Atoms) : Ideal.Paid params 40917 194929 106441742051 [] :=
  Ideal.Paid.append (o := params) (a := 40917) (b := 89305) (c := 194929)
    (x := 52515361948) (y := 53926380103) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M8595_194929 (atoms : Atoms) : Ideal.Paid params 8595 194929 209991785888 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 40917) (c := 194929)
    (x := 103550043837) (y := 106441742051) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_40917 atoms) (M40917_194929 atoms)

private theorem M194929_884559 (atoms : Atoms) : Ideal.Paid params 194929 884559 113018708595 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 425493) (c := 884559)
    (x := 56431327776) (y := 56587380819) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M884559_2212243 (atoms : Atoms) : Ideal.Paid params 884559 2212243 81865698914 [] :=
  Ideal.Paid.append (o := params) (a := 884559) (b := 1930871) (c := 2212243)
    (x := 68801077322) (y := 13064621592) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M194929_2212243 (atoms : Atoms) : Ideal.Paid params 194929 2212243 194884407509 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 884559) (c := 2212243)
    (x := 113018708595) (y := 81865698914) (xs := []) (ys := [])
    (by decide) (by decide) (M194929_884559 atoms) (M884559_2212243 atoms)

private theorem M8595_2212243 (atoms : Atoms) : Ideal.Paid params 8595 2212243 404876193397 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 194929) (c := 2212243)
    (x := 209991785888) (y := 194884407509) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_194929 atoms) (M194929_2212243 atoms)

private theorem M47_2212243 (atoms : Atoms) : Ideal.Paid params 47 2212243 843219394855 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 8595) (c := 2212243)
    (x := 438343201458) (y := 404876193397) (xs := []) (ys := [])
    (by decide) (by decide) (M47_8595 atoms) (M8595_2212243 atoms)

private theorem budget : ticks 156325152717 ≤ params.sharpMainLo - ticks 843219394855 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 156325152717 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 843219394855) (amount := 156325152717)
    valid logRange (M47_2212243 atoms) budget

end Ideal.G590
