import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G115 and Blocks.VerifiedGroups.V115. -/
namespace Ideal.G115

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨154239224622314,158095205237871,23,85837⟩
def heads : Array DesignQuote := #[
  ⟨1,4,34781652921789057986,11605593521790686693,6206061699145188330944202⟩,
  ⟨1,5,67384750485455544000,18383138295014906612,5764944568568692101538854⟩,
  ⟨1,6,115465974598507982879,27498555254059166435,5491147728900522028114845⟩,
  ⟨2,5,86730294547834051073,20789547450451820650,5658468019808848184096184⟩,
  ⟨2,6,158048504109970902698,32663577436575264367,5324778121463265907110673⟩,
  ⟨2,7,254893401724540541432,47924476004599238207,5056685382621516043549664⟩,
  ⟨3,7,366314132352591759651,59782640951459516615,5010894128764976025482802⟩,
  ⟨4,7,499132745823253393610,72106603451086328490,5001783412167221523618288⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22806873724,1054204630⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17936838730,679932681⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16746460587,601584786⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 4,13969069936,438824441⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74233789515 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,7,.progression 4,12580481841,364444890⟩,
  ⟨22,24,7,.progression 4,11985398368,334923205⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,7,.progression 3,10950515701,286232322⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 3,9696246350,230337679⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 1,8700061222,190068472⟩,
  ⟨35,66,6,.progression 1,8414615138,179370067⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 1,7655400177,152540304⟩,
  ⟨70,72,6,.progression 0,7220171570,138172369⟩,
  ⟨72,75,6,.progression 0,7022847499,131511797⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86233338971 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 0,6487701809,114320088⟩,
  ⟨79,80,6,.progression 0,6175417683,104940109⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 0,5757369027,93079529⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 0,5283385688,80688957⟩,
  ⟨84,85,6,.progression 11,10053455198,148475903⟩,
  ⟨85,86,6,.progression 11,9498161964,134224415⟩,
  ⟨86,87,6,.progression 11,4540084810,62016805⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,7963293890,99129181⟩,
  ⟨90,91,6,.progression 11,3751126258,44910882⟩,
  ⟨91,92,6,.progression 11,3697008016,43853956⟩,
  ⟨92,93,6,.progression 11,6860363645,77844752⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 71070852565 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 11,3279456026,36303645⟩,
  ⟨94,95,6,.progression 11,3160997122,34336253⟩,
  ⟨95,96,6,.progression 11,6066871985,64608025⟩,
  ⟨96,97,6,.progression 11,5734852457,59569539⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,6,.progression 10,10608116973,106094562⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,6,.progression 10,2455039092,23396168⟩,
  ⟨129,130,6,.progression 10,6881110389,63105305⟩,
  ⟨130,131,6,.progression 10,6561999485,58705365⟩,
  ⟨131,132,6,.progression 10,2074485433,18094660⟩,
  ⟨132,133,5,.progression 10,4010605623,34472707⟩,
  ⟨133,134,5,.progression 10,5750454432,48578800⟩,
  ⟨134,135,5,.progression 10,3705139501,30931403⟩,
  ⟨135,136,5,.progression 10,1784598882,14726123⟩,
  ⟨136,137,5,.progression 10,6718688526,54604465⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 69439942946 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 10,1586256493,12752802⟩,
  ⟨138,139,5,.progression 10,4580784898,36638936⟩,
  ⟨139,140,5,.progression 10,4392452628,35003205⟩,
  ⟨140,141,5,.progression 9,4183959059,33054262⟩,
  ⟨141,142,5,.progression 9,4007947599,31150556⟩,
  ⟨142,143,5,.progression 9,3817392016,29193337⟩,
  ⟨143,144,5,.progression 9,4865150752,36735933⟩,
  ⟨144,145,5,.progression 9,5792486826,43253135⟩,
  ⟨145,146,5,.progression 9,3296565424,24393859⟩,
  ⟨146,147,5,.progression 9,3185231515,23475297⟩,
  ⟨147,148,5,.progression 9,3044674180,22367783⟩,
  ⟨148,149,5,.progression 9,2903663944,21317875⟩,
  ⟨149,150,5,.progression 9,4653141507,34213819⟩,
  ⟨150,151,5,.progression 9,5327033137,39339943⟩,
  ⟨151,152,5,.progression 9,4222508095,31422216⟩,
  ⟨152,153,5,.progression 9,4061052874,30465400⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 64405079305 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3102194393,23552133⟩,
  ⟨154,155,5,.progression 9,4441331794,34216308⟩,
  ⟨155,156,5,.progression 9,2852334623,22274061⟩,
  ⟨156,157,5,.progression 9,4744807120,37837222⟩,
  ⟨157,158,5,.progression 9,3253998905,26443057⟩,
  ⟨158,159,5,.progression 9,3758757506,31138901⟩,
  ⟨159,160,5,.progression 9,3590403720,30502058⟩,
  ⟨160,161,5,.progression 9,4008679776,34955442⟩,
  ⟨161,162,5,.progression 9,4931442711,44223864⟩,
  ⟨162,163,5,.progression 9,4192059434,38743187⟩,
  ⟨163,192,5,.progression 9,3021932781,28725963⟩,
  ⟨192,193,5,.progression 9,3856249288,37873864⟩,
  ⟨193,194,5,.progression 9,3703761132,37533678⟩,
  ⟨194,195,4,.progression 9,4026613709,41942630⟩,
  ⟨195,196,4,.progression 9,2551739169,27737294⟩,
  ⟨196,197,4,.progression 9,5683572241,64326542⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 62281904506 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,4,.progression 9,3495770361,41157427⟩,
  ⟨198,199,4,.progression 9,4843750396,59238046⟩,
  ⟨199,200,4,.progression 9,3555454376,45428377⟩,
  ⟨200,201,4,.progression 9,3419049507,45345228⟩,
  ⟨201,202,4,.progression 9,3601504327,49813893⟩,
  ⟨202,256,4,.progression 9,3457501134,49783692⟩,
  ⟨256,257,2,.progression 9,4523156238,67884562⟩,
  ⟨257,258,3,.progression 9,3187508282,49804388⟩,
  ⟨258,260,3,.progression 9,4143414720,67988524⟩,
  ⟨260,261,3,.progression 9,4492969001,77167683⟩,
  ⟨261,262,3,.progression 9,3291052309,59119786⟩,
  ⟨262,264,3,.progression 9,3389596112,63814461⟩,
  ⟨264,265,3,.progression 8,5342853111,105011019⟩,
  ⟨265,266,1,.progression 8,3328852322,68478192⟩,
  ⟨266,267,1,.progression 8,3824810093,82211964⟩,
  ⟨267,269,1,.progression 8,3049488914,68577807⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 61947556252 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,1,.progression 8,4102746776,96134352⟩,
  ⟨270,271,1,.geometry,4107817537,96777587⟩,
  ⟨271,273,1,.geometry,3948060443,88353570⟩,
  ⟨273,274,1,.geometry,4120946679,87033658⟩,
  ⟨274,275,1,.geometry,3786967989,75641998⟩,
  ⟨275,277,1,.geometry,3795802769,71819053⟩,
  ⟨277,278,1,.geometry,3790512601,67700701⟩,
  ⟨278,279,1,.geometry,3785870436,63931407⟩,
  ⟨279,281,0,.geometry,4185127651,66599172⟩,
  ⟨281,282,0,.geometry,3479578986,52598113⟩,
  ⟨282,283,0,.geometry,4096638603,58582508⟩,
  ⟨283,284,0,.geometry,3805996767,51622426⟩,
  ⟨284,286,0,.geometry,3889928517,50085826⟩,
  ⟨286,287,0,.geometry,4285622866,52115123⟩,
  ⟨287,288,0,.geometry,3670928084,42162478⟩,
  ⟨288,290,0,.geometry,4145803826,45103548⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 64064612050 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3284201029,33832021⟩,
  ⟨291,320,0,.geometry,4393455816,42791171⟩,
  ⟨320,322,0,.geometry,3663387033,33668641⟩,
  ⟨322,323,0,.geometry,3699786887,32195949⟩,
  ⟨323,325,0,.geometry,4399493881,36144433⟩,
  ⟨325,326,0,.geometry,4298722441,33220077⟩,
  ⟨326,327,0,.geometry,4056066953,29590323⟩,
  ⟨327,328,11,.geometry,3819783727,26366543⟩,
  ⟨328,330,11,.geometry,3876977194,25371861⟩,
  ⟨330,331,11,.geometry,3918274053,24259794⟩,
  ⟨331,332,11,.geometry,3818289229,22358096⟩,
  ⟨332,334,11,.geometry,4357399209,24166030⟩,
  ⟨334,335,11,.geometry,4058261922,21299221⟩,
  ⟨335,336,11,.geometry,3950403459,19604947⟩,
  ⟨336,340,11,.geometry,3844274769,18024019⟩,
  ⟨340,341,11,.geometry,4388430985,19465449⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 64269567162 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4213711308,17657740⟩,
  ⟨345,349,11,.geometry,3797960186,15015429⟩,
  ⟨349,352,11,.geometry,4126712869,15419747⟩,
  ⟨352,384,11,.geometry,4197860902,14817347⟩,
  ⟨384,389,11,.geometry,3854331386,12797834⟩,
  ⟨389,394,11,.geometry,4262922864,13379187⟩,
  ⟨394,398,11,.geometry,4341241635,12815855⟩,
  ⟨398,402,11,.geometry,4375959398,12170945⟩,
  ⟨402,407,11,.geometry,4326164942,11319390⟩,
  ⟨407,411,11,.geometry,4029465606,9942169⟩,
  ⟨411,418,11,.geometry,4338156927,10059231⟩,
  ⟨418,452,11,.geometry,4155518025,9074367⟩,
  ⟨452,458,11,.geometry,4628555790,9490076⟩,
  ⟨458,463,11,.geometry,4217451840,8118570⟩,
  ⟨463,470,11,.geometry,4350261448,7864976⟩,
  ⟨470,475,11,.geometry,4938732287,8368623⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 68343318899 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,11,.geometry,4493136644,7138268⟩,
  ⟨482,516,10,.geometry,4610580378,6876663⟩,
  ⟨516,522,10,.geometry,4514392870,6358007⟩,
  ⟨522,528,10,.geometry,4572004886,6075766⟩,
  ⟨528,533,10,.geometry,5055877846,6327474⟩,
  ⟨533,540,10,.geometry,4467112204,5267532⟩,
  ⟨540,546,10,.geometry,4598254975,5109858⟩,
  ⟨546,581,10,.geometry,4844931789,5067981⟩,
  ⟨581,589,10,.geometry,4880917433,4804207⟩,
  ⟨589,594,10,.geometry,3425483243,3196582⟩,
  ⟨594,596,10,.off,1381873804,0⟩,
  ⟨596,604,10,.off,5030955075,0⟩,
  ⟨604,611,10,.off,4992511024,0⟩,
  ⟨611,647,10,.off,4838501426,0⟩,
  ⟨647,654,10,.off,4977856808,0⟩,
  ⟨654,662,10,.off,4952576707,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 69975 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 69975 71693189450 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨662,674,10,.off,5320062297,0⟩,
  ⟨674,716,10,.off,5181823483,0⟩,
  ⟨716,728,10,.off,5375241591,0⟩,
  ⟨728,769,10,.off,5346837443,0⟩,
  ⟨769,772,10,.off,1017136498,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 85837 69975 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 69975 85837 22241101312 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M39_152 (atoms : Atoms) : Ideal.Paid params 39 152 157304191536 [] :=
  Ideal.Paid.append (o := params) (a := 39) (b := 75) (c := 152)
    (x := 86233338971) (y := 71070852565) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M23_152 (atoms : Atoms) : Ideal.Paid params 23 152 231537981051 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 152)
    (x := 74233789515) (y := 157304191536) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M39_152 atoms)

private theorem M321_1491 (atoms : Atoms) : Ideal.Paid params 321 1491 126686983811 [] :=
  Ideal.Paid.append (o := params) (a := 321) (b := 689) (c := 1491)
    (x := 64405079305) (y := 62281904506) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M152_1491 (atoms : Atoms) : Ideal.Paid params 152 1491 196126926757 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 1491)
    (x := 69439942946) (y := 126686983811) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M321_1491 atoms)

private theorem M23_1491 (atoms : Atoms) : Ideal.Paid params 23 1491 427664907808 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 152) (c := 1491)
    (x := 231537981051) (y := 196126926757) (xs := []) (ys := [])
    (by decide) (by decide) (M23_152 atoms) (M152_1491 atoms)

private theorem M3245_15427 (atoms : Atoms) : Ideal.Paid params 3245 15427 128334179212 [] :=
  Ideal.Paid.append (o := params) (a := 3245) (b := 7073) (c := 15427)
    (x := 64064612050) (y := 64269567162) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1491_15427 (atoms : Atoms) : Ideal.Paid params 1491 15427 190281735464 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 15427)
    (x := 61947556252) (y := 128334179212) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M3245_15427 atoms)

private theorem M33664_85837 (atoms : Atoms) : Ideal.Paid params 33664 85837 93934290762 [] :=
  Ideal.Paid.append (o := params) (a := 33664) (b := 69975) (c := 85837)
    (x := 71693189450) (y := 22241101312) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M15427_85837 (atoms : Atoms) : Ideal.Paid params 15427 85837 162277609661 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 85837)
    (x := 68343318899) (y := 93934290762) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M33664_85837 atoms)

private theorem M1491_85837 (atoms : Atoms) : Ideal.Paid params 1491 85837 352559345125 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 15427) (c := 85837)
    (x := 190281735464) (y := 162277609661) (xs := []) (ys := [])
    (by decide) (by decide) (M1491_15427 atoms) (M15427_85837 atoms)

private theorem M23_85837 (atoms : Atoms) : Ideal.Paid params 23 85837 780224252933 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 1491) (c := 85837)
    (x := 427664907808) (y := 352559345125) (xs := []) (ys := [])
    (by decide) (by decide) (M23_1491 atoms) (M1491_85837 atoms)

private theorem budget : ticks 219638608355 ≤ params.sharpMainLo - ticks 780224252933 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 219638608355 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 780224252933) (amount := 219638608355)
    valid logRange (M23_85837 atoms) budget

end Ideal.G115
