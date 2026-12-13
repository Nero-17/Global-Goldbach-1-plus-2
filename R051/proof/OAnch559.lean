import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G559 and Blocks.VerifiedGroups.V559. -/
namespace Ideal.G559

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨65898240000000000,69061355520000000,43,1337341⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1995075580776673206,665700060505207834,7358118317369620094330061⟩,
  ⟨1,5,3865190120005446416,1054461906863236031,6835114809517367685664444⟩,
  ⟨2,5,4974853552910874354,1192494202873502222,6708872583484065380124468⟩,
  ⟨2,6,9065669806238197159,1873591853360867915,6313238464397555476155434⟩,
  ⟨2,7,14620696480695342302,2748961224261416798,5995378573849419313992279⟩,
  ⟨2,8,21884571659230061623,3834833817587288202,5759904032108730435639303⟩,
  ⟨2,9,31104362791779580535,5143092879765718075,5590697875949298460948140⟩,
  ⟨2,10,42119499105145247387,6662488540411289727,5444365804019880190180536⟩,
  ⟨2,11,55256266147689065641,8407894310778021869,5331439712604886557793721⟩,
  ⟨2,12,70464430719748861223,10375202134091914513,5236569206726033483585229⟩,
  ⟨3,12,116552360572193053864,14916800853465492778,5082483702780156616324713⟩,
  ⟨4,12,200145926853732505532,22172689407446395821,5035360534038835365242363⟩,
  ⟨5,12,335799595314801752674,32618028152467400675,5014491036755954419185767⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨23,24,12,.progression 10,11984820524,304164800⟩,
  ⟨24,25,13,.geometry,0,0⟩,
  ⟨25,27,12,.progression 9,10946933588,257158786⟩,
  ⟨27,28,13,.geometry,0,0⟩,
  ⟨28,29,13,.geometry,0,0⟩,
  ⟨29,31,12,.progression 9,9689533803,205212258⟩,
  ⟨31,32,13,.geometry,0,0⟩,
  ⟨32,33,13,.geometry,0,0⟩,
  ⟨33,35,12,.progression 8,8692325443,168122403⟩,
  ⟨35,66,12,.progression 8,8406576233,158168941⟩,
  ⟨66,67,13,.geometry,0,0⟩,
  ⟨67,70,12,.progression 7,7646548426,132976434⟩,
  ⟨70,72,12,.progression 7,7210844301,119396107⟩,
  ⟨72,75,12,.progression 7,7013297503,113532790⟩,
  ⟨75,76,13,.geometry,0,0⟩,
  ⟨76,79,12,.progression 6,6477543344,98349297⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 81 43 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 43 81 79625504981 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨79,80,12,.progression 6,6164894838,89845742⟩,
  ⟨80,81,13,.geometry,0,0⟩,
  ⟨81,82,12,.progression 6,5746345586,79084988⟩,
  ⟨82,83,13,.geometry,0,0⟩,
  ⟨83,84,12,.progression 5,5271779372,67534068⟩,
  ⟨84,85,12,.progression 5,10029591168,123353597⟩,
  ⟨85,86,12,.progression 5,9473580315,111316440⟩,
  ⟨86,87,12,.progression 5,4527516787,51352733⟩,
  ⟨87,88,13,.geometry,0,0⟩,
  ⟨88,89,13,.geometry,0,0⟩,
  ⟨89,90,11,.progression 4,7932026491,80944358⟩,
  ⟨90,91,11,.progression 4,3734134057,36356440⟩,
  ⟨91,92,11,.progression 4,3679691343,35420807⟩,
  ⟨92,93,11,.progression 3,6822539058,62089474⟩,
  ⟨93,94,11,.progression 3,3259630406,28588318⟩,
  ⟨94,95,11,.progression 3,3140446857,26739929⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 166 81 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 81 166 70574803172 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨95,96,11,.progression 3,6024197957,49655214⟩,
  ⟨96,97,11,.progression 3,5690115423,44905286⟩,
  ⟨97,98,13,.geometry,0,0⟩,
  ⟨98,99,11,.progression 2,10513191080,78034789⟩,
  ⟨99,128,13,.geometry,0,0⟩,
  ⟨128,129,11,.progression 2,2430038634,16919612⟩,
  ⟨129,130,11,.progression 1,6802939130,44844510⟩,
  ⟨130,131,11,.progression 1,6481704445,41113104⟩,
  ⟨131,132,11,.progression 1,2046958852,12451864⟩,
  ⟨132,133,11,.progression 1,3954650615,23441614⟩,
  ⟨133,134,11,.progression 1,5667279907,32491200⟩,
  ⟨134,135,11,.progression 1,3650049171,20417028⟩,
  ⟨135,136,11,.progression 0,1757240405,9558341⟩,
  ⟨136,137,11,.progression 0,6610376903,34229153⟩,
  ⟨137,138,11,.progression 0,1559419660,7716656⟩,
  ⟨138,139,11,.progression 0,4500717411,21627174⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 353 166 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 166 353 68126285138 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨139,140,11,.progression 0,4312840393,20082372⟩,
  ⟨140,141,10,.progression 0,4104352603,18452584⟩,
  ⟨141,142,10,.progression 0,3926990144,17141729⟩,
  ⟨142,143,10,.progression 16,3734948794,15769037⟩,
  ⟨143,144,10,.progression 16,4753443408,19341278⟩,
  ⟨144,145,10,.progression 16,5650519423,22116239⟩,
  ⟨145,146,10,.progression 16,3209912061,12060272⟩,
  ⟨146,147,10,.progression 16,3097642422,11343616⟩,
  ⟨147,148,10,.progression 16,2955886323,10475691⟩,
  ⟨148,149,10,.progression 16,2813648867,9647875⟩,
  ⟨149,150,10,.progression 16,4501462831,15035716⟩,
  ⟨150,151,10,.progression 16,5142695728,16671362⟩,
  ⟨151,152,10,.progression 16,4066887214,12795777⟩,
  ⟨152,153,10,.progression 16,3903902930,12017576⟩,
  ⟨153,154,10,.progression 16,2975055900,8940474⟩,
  ⟨154,155,10,.progression 16,4248523756,12486729⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 759 353 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 353 759 63633091124 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨155,156,10,.progression 16,2722695420,7873058⟩,
  ⟨156,157,10,.progression 15,4515376754,12645995⟩,
  ⟨157,158,10,.progression 15,3088679057,8414795⟩,
  ⟨158,159,10,.progression 15,3558780338,9458725⟩,
  ⟨159,160,10,.progression 15,3388543593,8757194⟩,
  ⟨160,161,10,.progression 15,3771104392,9504007⟩,
  ⟨161,162,10,.progression 15,4623356675,11382582⟩,
  ⟨162,163,10,.progression 15,3915874160,9434845⟩,
  ⟨163,192,10,.progression 15,2813264186,6661686⟩,
  ⟨192,193,10,.progression 15,3575794261,8324126⟩,
  ⟨193,194,10,.progression 15,3421280210,7856771⟩,
  ⟨194,195,10,.progression 15,3707593579,8430120⟩,
  ⟨195,196,10,.progression 15,2344545766,5271747⟩,
  ⟨196,197,10,.progression 15,5211244784,11630495⟩,
  ⟨197,198,10,.progression 15,3198591237,7106407⟩,
  ⟨198,199,10,.progression 14,4422856422,9668877⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1643 759 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 759 1643 58422002264 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨199,200,10,.progression 14,3238581594,6943164⟩,
  ⟨200,201,10,.progression 14,3107654376,6567713⟩,
  ⟨201,202,10,.progression 14,3265331788,6807091⟩,
  ⟨202,256,9,.progression 14,3125667090,6449333⟩,
  ⟨256,257,9,.progression 14,4072868085,8343879⟩,
  ⟨257,258,9,.progression 14,2864344592,5842017⟩,
  ⟨258,260,9,.progression 14,3717182005,7562300⟩,
  ⟨260,261,9,.progression 14,4024292756,8189443⟩,
  ⟨261,262,9,.progression 14,2942890246,6005170⟩,
  ⟨262,264,9,.progression 14,3025557675,6207304⟩,
  ⟨264,265,9,.progression 14,4760668422,9839205⟩,
  ⟨265,266,9,.progression 14,2962120756,6187036⟩,
  ⟨266,267,9,.progression 14,3399741240,7189727⟩,
  ⟨267,269,8,.progression 14,2705690325,5812148⟩,
  ⟨269,270,8,.progression 14,3633136401,7933078⟩,
  ⟨270,271,8,.progression 14,3629176610,8091967⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3577 1643 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1643 3577 54588874536 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨271,273,8,.progression 14,3480570217,7919755⟩,
  ⟨273,274,8,.progression 14,3623891675,8452102⟩,
  ⟨274,275,8,.progression 14,3321858424,7947506⟩,
  ⟨275,277,7,.progression 14,3318673696,8156714⟩,
  ⟨277,278,7,.progression 14,3301254297,8363906⟩,
  ⟨278,279,7,.progression 14,3284386877,8581304⟩,
  ⟨279,281,7,.progression 14,3616562916,9776408⟩,
  ⟨281,282,7,.progression 14,3004504331,8387062⟩,
  ⟨282,283,7,.progression 14,3534186973,10224021⟩,
  ⟨283,284,7,.progression 14,3280563621,9826691⟩,
  ⟨284,286,7,.progression 14,3349893205,10391127⟩,
  ⟨286,287,6,.progression 14,3683375794,11891707⟩,
  ⟨287,288,6,.progression 14,3147384624,10585800⟩,
  ⟨288,290,6,.progression 14,3546006379,12404929⟩,
  ⟨290,291,6,.progression 14,2802026748,10201793⟩,
  ⟨291,320,6,.progression 14,3738441465,14185399⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7797 3577 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3577 7797 54190877466 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨320,322,6,.progression 14,3108314254,12312435⟩,
  ⟨322,323,5,.progression 14,3127003310,12913534⟩,
  ⟨323,325,5,.progression 14,3701592431,15978383⟩,
  ⟨325,326,5,.progression 14,3598824065,16284372⟩,
  ⟨326,327,5,.progression 14,3379243292,15983579⟩,
  ⟨327,328,5,.progression 14,3173596150,15688984⟩,
  ⟨328,330,5,.progression 14,3218830384,16631537⟩,
  ⟨330,331,5,.progression 14,3250614359,17583209⟩,
  ⟨331,332,5,.progression 14,3165106434,17925758⟩,
  ⟨332,334,5,.progression 13,3609029847,21359027⟩,
  ⟨334,335,5,.progression 13,3358353885,20737251⟩,
  ⟨335,336,4,.progression 13,3263693133,21053969⟩,
  ⟨336,340,4,.progression 13,3166739486,21380291⟩,
  ⟨340,341,4,.progression 13,3604322995,25437361⟩,
  ⟨341,345,4,.geometry,3449987146,24828561⟩,
  ⟨345,349,4,.geometry,3099272649,21113199⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 17007 7797 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7797 17007 53571735270 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨349,352,4,.geometry,3356348861,21681703⟩,
  ⟨352,384,4,.geometry,3402394631,20834659⟩,
  ⟨384,389,4,.geometry,3111972286,17995016⟩,
  ⟨389,394,4,.geometry,3429319354,18812447⟩,
  ⟨394,398,4,.geometry,3478073086,18020336⟩,
  ⟨398,402,3,.geometry,3491290211,17113520⟩,
  ⟨402,407,3,.geometry,3428239670,15916142⟩,
  ⟨407,411,3,.geometry,3171801102,13979628⟩,
  ⟨411,418,3,.geometry,3389991718,14144216⟩,
  ⟨418,452,3,.geometry,3223870677,12759395⟩,
  ⟨452,458,3,.geometry,3562989900,13343907⟩,
  ⟨458,463,3,.geometry,3220671033,11415433⟩,
  ⟨463,470,3,.geometry,3295141796,11058845⟩,
  ⟨470,475,3,.geometry,3708814533,11767000⟩,
  ⟨475,482,3,.geometry,3344773575,10037001⟩,
  ⟨482,516,2,.geometry,3404515651,9669148⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 37114 17007 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 17007 37114 54258756480 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨516,522,2,.geometry,3317720618,8939860⟩,
  ⟨522,528,2,.geometry,3343443213,8542991⟩,
  ⟨528,533,2,.geometry,3677807130,8896892⟩,
  ⟨533,540,2,.geometry,3232005691,7406518⟩,
  ⟨540,546,2,.geometry,3308491244,7184799⟩,
  ⟨546,581,2,.geometry,3465761105,7125897⟩,
  ⟨581,589,1,.geometry,3467603409,6754993⟩,
  ⟨589,596,1,.geometry,3391582159,6256738⟩,
  ⟨596,604,1,.geometry,3522492336,6152897⟩,
  ⟨604,611,1,.geometry,3469420073,5742615⟩,
  ⟨611,647,1,.geometry,3335562529,5221180⟩,
  ⟨647,654,1,.geometry,3403983169,5043700⟩,
  ⟨654,662,1,.geometry,3358696752,4710696⟩,
  ⟨662,674,1,.geometry,3576616755,4742074⟩,
  ⟨674,716,1,.geometry,3452538216,4325727⟩,
  ⟨716,728,1,.geometry,3548445971,4199716⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 81003 37114 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 37114 81003 54973417663 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨728,769,1,.geometry,3496750132,3910989⟩,
  ⟨769,782,0,.geometry,3450853191,3653937⟩,
  ⟨782,795,0,.geometry,3601805371,3612777⟩,
  ⟨795,837,0,.geometry,3494170782,3320385⟩,
  ⟨837,852,0,.geometry,3512938024,3160306⟩,
  ⟨852,866,0,.geometry,3524039576,2999462⟩,
  ⟨866,910,0,.geometry,3514741888,2830409⟩,
  ⟨910,924,0,.geometry,3508679854,2672695⟩,
  ⟨924,968,0,.geometry,3631593053,2616495⟩,
  ⟨968,981,0,.geometry,3570921508,2431286⟩,
  ⟨981,1024,0,.geometry,3632683985,2336648⟩,
  ⟨1024,1037,0,.geometry,3526552775,2144040⟩,
  ⟨1037,1051,0,.geometry,3718306046,2133646⟩,
  ⟨1051,1097,0,.geometry,3579043162,1938941⟩,
  ⟨1097,1155,0,.geometry,3572535973,1826681⟩,
  ⟨1155,1182,16,.geometry,3708280172,1789742⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 176807 81003 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 81003 176807 57087273931 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1182,1238,16,.geometry,3677910232,1681171⟩,
  ⟨1238,1291,16,.geometry,3708318353,1605565⟩,
  ⟨1291,1345,16,.geometry,3650506098,1495791⟩,
  ⟨1345,1372,16,.geometry,3769683498,1461484⟩,
  ⟨1372,1377,16,.geometry,3693817541,1353872⟩,
  ⟨1377,1410,16,.geometry,3679765733,1276448⟩,
  ⟨1410,1415,16,.geometry,3779303629,1238486⟩,
  ⟨1415,1420,16,.geometry,3696258854,1145223⟩,
  ⟨1420,1425,16,.geometry,3808297878,1114556⟩,
  ⟨1425,1429,16,.geometry,3734636469,1032418⟩,
  ⟨1429,1433,16,.geometry,3741278166,976241⟩,
  ⟨1433,1439,16,.geometry,3880836862,955543⟩,
  ⟨1439,1443,16,.geometry,3910555498,908327⟩,
  ⟨1443,1476,16,.geometry,3879315050,849245⟩,
  ⟨1476,1480,16,.geometry,3887461701,802118⟩,
  ⟨1480,1485,16,.geometry,3865670502,751178⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 385936 176807 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 176807 385936 60382263730 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1485,1490,16,.geometry,3918282551,717481⟩,
  ⟨1490,1491,16,.geometry,1014016082,178523⟩,
  ⟨1491,1495,16,.off,3004640034,0⟩,
  ⟨1495,1499,16,.off,4047388969,0⟩,
  ⟨1499,1539,16,.off,3998592397,0⟩,
  ⟨1539,1544,16,.off,4113997108,0⟩,
  ⟨1544,1549,16,.off,4153329354,0⟩,
  ⟨1549,1554,16,.off,4190023069,0⟩,
  ⟨1554,1600,16,.off,4198006450,0⟩,
  ⟨1600,1605,16,.off,4308065965,0⟩,
  ⟨1605,1610,15,.off,4313071376,0⟩,
  ⟨1610,1615,15,.off,4330893923,0⟩,
  ⟨1615,1666,15,.off,4390220346,0⟩,
  ⟨1666,1671,15,.off,4431789291,0⟩,
  ⟨1671,1676,15,.off,4417609854,0⟩,
  ⟨1676,1729,15,.off,4505953401,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 802322 385936 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 385936 802322 63336776174 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1729,1734,15,.off,4511468019,0⟩,
  ⟨1734,1739,15,.off,4562639005,0⟩,
  ⟨1739,1795,15,.off,4587015739,0⟩,
  ⟨1795,1800,15,.off,4620948141,0⟩,
  ⟨1800,1856,15,.off,4674028726,0⟩,
  ⟨1856,1861,15,.off,4689640456,0⟩,
  ⟨1861,1920,15,.off,4813407810,0⟩,
  ⟨1920,1925,15,.off,4887159838,0⟩,
  ⟨1925,1985,15,.off,4851719062,0⟩,
  ⟨1985,1991,15,.off,4977218323,0⟩,
  ⟨1991,3523,15,.off,2349677898,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1337341 802322 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 802322 1337341 49524923017 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M81_353 (atoms : Atoms) : Ideal.Paid params 81 353 138701088310 [] :=
  Ideal.Paid.append (o := params) (a := 81) (b := 166) (c := 353)
    (x := 70574803172) (y := 68126285138) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M43_353 (atoms : Atoms) : Ideal.Paid params 43 353 218326593291 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 81) (c := 353)
    (x := 79625504981) (y := 138701088310) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M81_353 atoms)

private theorem M353_1643 (atoms : Atoms) : Ideal.Paid params 353 1643 122055093388 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 759) (c := 1643)
    (x := 63633091124) (y := 58422002264) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1643_7797 (atoms : Atoms) : Ideal.Paid params 1643 7797 108779752002 [] :=
  Ideal.Paid.append (o := params) (a := 1643) (b := 3577) (c := 7797)
    (x := 54588874536) (y := 54190877466) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M353_7797 (atoms : Atoms) : Ideal.Paid params 353 7797 230834845390 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 1643) (c := 7797)
    (x := 122055093388) (y := 108779752002) (xs := []) (ys := [])
    (by decide) (by decide) (M353_1643 atoms) (M1643_7797 atoms)

private theorem M43_7797 (atoms : Atoms) : Ideal.Paid params 43 7797 449161438681 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 353) (c := 7797)
    (x := 218326593291) (y := 230834845390) (xs := []) (ys := [])
    (by decide) (by decide) (M43_353 atoms) (M353_7797 atoms)

private theorem M17007_81003 (atoms : Atoms) : Ideal.Paid params 17007 81003 109232174143 [] :=
  Ideal.Paid.append (o := params) (a := 17007) (b := 37114) (c := 81003)
    (x := 54258756480) (y := 54973417663) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7797_81003 (atoms : Atoms) : Ideal.Paid params 7797 81003 162803909413 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 17007) (c := 81003)
    (x := 53571735270) (y := 109232174143) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M17007_81003 atoms)

private theorem M81003_385936 (atoms : Atoms) : Ideal.Paid params 81003 385936 117469537661 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 176807) (c := 385936)
    (x := 57087273931) (y := 60382263730) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M385936_1337341 (atoms : Atoms) : Ideal.Paid params 385936 1337341 112861699191 [] :=
  Ideal.Paid.append (o := params) (a := 385936) (b := 802322) (c := 1337341)
    (x := 63336776174) (y := 49524923017) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M81003_1337341 (atoms : Atoms) : Ideal.Paid params 81003 1337341 230331236852 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 385936) (c := 1337341)
    (x := 117469537661) (y := 112861699191) (xs := []) (ys := [])
    (by decide) (by decide) (M81003_385936 atoms) (M385936_1337341 atoms)

private theorem M7797_1337341 (atoms : Atoms) : Ideal.Paid params 7797 1337341 393135146265 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 81003) (c := 1337341)
    (x := 162803909413) (y := 230331236852) (xs := []) (ys := [])
    (by decide) (by decide) (M7797_81003 atoms) (M81003_1337341 atoms)

private theorem M43_1337341 (atoms : Atoms) : Ideal.Paid params 43 1337341 842296584946 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 7797) (c := 1337341)
    (x := 449161438681) (y := 393135146265) (xs := []) (ys := [])
    (by decide) (by decide) (M43_7797 atoms) (M7797_1337341 atoms)

private theorem budget : ticks 157303221387 ≤ params.sharpMainLo - ticks 842296584946 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 157303221387 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 842296584946) (amount := 157303221387)
    valid logRange (M43_1337341 atoms) budget

end Ideal.G559
