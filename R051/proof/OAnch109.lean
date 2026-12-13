import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G109 and Blocks.VerifiedGroups.V109. -/
namespace Ideal.G109

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨133000000000000,136325000000000,23,85837⟩
def heads : Array DesignQuote := #[
  ⟨1,4,37456050136257802614,12497954961778939456,6206061783193144188483025⟩,
  ⟨1,5,72566032259169391835,19796629447332257117,5764944646642651096654575⟩,
  ⟨1,6,124344270277640467967,29612936592509022555,5491147803266482970692088⟩,
  ⟨2,5,93399070815499927915,22388068927596131702,5658468096440807936558052⟩,
  ⟨2,6,170201005679281035776,35175100603550076155,5324778193576103033041272⟩,
  ⟨2,7,274492402546335354221,51609419332818445360,5056685451103605076369671⟩,
  ⟨3,7,394480364947768453684,64379366096587105829,5010894196626919550673398⟩,
  ⟨4,7,537511507795163939965,77650925882115704048,5001783479905779696944901⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22812371308,1058422849⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17942477109,684329933⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16752139139,606033323⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 4,13974854399,441828286⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74272456346 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,7,.progression 4,12586327503,367502325⟩,
  ⟨22,24,7,.progression 4,11991272236,338005374⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,7,.progression 3,10956442091,288116806⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 1,9700853123,232003811⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 1,8704720045,191729419⟩,
  ⟨35,66,6,.progression 1,8419290552,181040809⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 1,7660120837,154238222⟩,
  ⟨70,72,6,.progression 0,7224919781,139195164⟩,
  ⟨72,75,6,.progression 0,7027609406,132539722⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86295927226 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 0,6492501610,115362419⟩,
  ⟨79,80,6,.progression 0,6180241170,105991452⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 0,5762226385,94143676⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5288284033,81764746⟩,
  ⟨84,85,6,.progression 11,10063299684,149665977⟩,
  ⟨85,86,6,.progression 11,9508060341,135426687⟩,
  ⟨86,87,6,.progression 11,4545055483,62622789⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,7973360982,100369524⟩,
  ⟨90,91,6,.progression 11,3756188053,45537469⟩,
  ⟨91,92,6,.progression 11,3702077115,44482144⟩,
  ⟨92,93,6,.progression 11,6870572858,79117296⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 71156351893 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 11,3284582144,36944787⟩,
  ⟨94,95,6,.progression 11,3166140975,34981401⟩,
  ⟨95,96,6,.progression 11,6077199447,65907310⟩,
  ⟨96,97,6,.progression 11,5745233506,60881006⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,6,.progression 10,10629030051,107565757⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,6,.progression 10,2460304610,23769026⟩,
  ⟨129,130,6,.progression 10,6897004768,64237254⟩,
  ⟨130,131,6,.progression 10,6577962464,59846668⟩,
  ⟨131,132,5,.progression 10,2079126957,18478580⟩,
  ⟨132,133,5,.progression 10,4018608118,35245043⟩,
  ⟨133,134,5,.progression 10,5762510305,49746172⟩,
  ⟨134,135,5,.progression 10,3713203075,31714120⟩,
  ⟨135,136,5,.progression 10,1788645084,15119931⟩,
  ⟨136,137,5,.progression 10,6734966743,56195641⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 69595150943 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 10,1590348095,13154358⟩,
  ⟨138,139,5,.progression 10,4593104061,37851153⟩,
  ⟨139,140,5,.progression 9,4404820677,36189394⟩,
  ⟨140,141,5,.progression 9,4196383714,33823508⟩,
  ⟨141,142,5,.progression 9,4020422454,31925506⟩,
  ⟨142,143,5,.progression 9,3829923783,29974763⟩,
  ⟨143,144,5,.progression 9,4881930323,37785858⟩,
  ⟨144,145,5,.progression 9,5813556483,44576376⟩,
  ⟨145,146,5,.progression 9,3309269282,25194873⟩,
  ⟨146,147,5,.progression 9,3197976122,24280941⟩,
  ⟨147,148,5,.progression 9,3057472162,23179503⟩,
  ⟨148,149,5,.progression 9,2916518199,22136004⟩,
  ⟨149,150,5,.progression 9,4674643176,35586234⟩,
  ⟨150,151,5,.progression 9,5352947415,40999634⟩,
  ⟨151,152,5,.progression 9,4244203157,32816672⟩,
  ⟨152,153,5,.progression 9,4082826099,31868756⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 64667688735 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3119687260,24683286⟩,
  ⟨154,155,5,.progression 9,4467684006,35925909⟩,
  ⟨155,156,5,.progression 9,2869963346,23420696⟩,
  ⟨156,157,5,.progression 9,4775801749,39860302⟩,
  ⟨157,158,5,.progression 9,3276221204,27897607⟩,
  ⟨158,159,5,.progression 9,3785518268,32895077⟩,
  ⟨159,160,5,.progression 9,3617277963,32271180⟩,
  ⟨160,161,5,.progression 9,4040160823,37033992⟩,
  ⟨161,162,5,.progression 9,4972084172,46915206⟩,
  ⟨162,163,5,.progression 9,4228335256,41152617⟩,
  ⟨163,192,5,.progression 9,3049240118,30544498⟩,
  ⟨192,193,5,.progression 9,3892808413,40315622⟩,
  ⟨193,194,4,.progression 9,3734348047,39991218⟩,
  ⟨194,195,4,.progression 9,4053756862,44722422⟩,
  ⟨195,196,4,.progression 9,2569919587,29604727⟩,
  ⟨196,197,4,.progression 9,5726176113,68714528⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 62774932074 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,4,.progression 9,3523270926,43997099⟩,
  ⟨198,199,4,.progression 9,4883627123,63365539⟩,
  ⟨199,200,4,.progression 9,3586262665,48625808⟩,
  ⟨200,201,4,.progression 9,3449970424,48561527⟩,
  ⟨201,202,4,.progression 9,3635655321,53374945⟩,
  ⟨202,256,2,.progression 9,3489120243,53366685⟩,
  ⟨256,257,3,.progression 9,4554625493,72800988⟩,
  ⟨257,258,3,.progression 9,3208318839,53430441⟩,
  ⟨258,260,3,.progression 9,4171919837,72966615⟩,
  ⟨260,261,3,.progression 9,4525408410,82844708⟩,
  ⟨261,262,3,.progression 9,3315959008,63487402⟩,
  ⟨262,264,1,.progression 8,3416025916,68534569⟩,
  ⟨264,265,1,.progression 8,5381876035,112565980⟩,
  ⟨265,266,1,.progression 8,3353505377,73437727⟩,
  ⟨266,267,1,.progression 8,3854517789,88200357⟩,
  ⟨267,269,1,.progression 8,3074351122,73599655⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 62497574573 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,1,.geometry,4137688000,101963739⟩,
  ⟨270,271,1,.geometry,4144583494,96339037⟩,
  ⟨271,273,1,.geometry,3984968276,87953194⟩,
  ⟨273,274,1,.geometry,4161383209,86639262⟩,
  ⟨274,275,1,.geometry,3825878819,75299225⟩,
  ⟨275,277,1,.geometry,3836565793,71493604⟩,
  ⟨277,278,1,.geometry,3833150856,67393914⟩,
  ⟨278,279,0,.geometry,3824155537,63641701⟩,
  ⟨279,281,0,.geometry,4215906073,66297378⟩,
  ⟨281,282,0,.geometry,3506361584,52359764⟩,
  ⟨282,283,0,.geometry,4129744607,58317041⟩,
  ⟨283,284,0,.geometry,3838199420,51388499⟩,
  ⟨284,286,0,.geometry,3924345481,49858863⟩,
  ⟨286,287,0,.geometry,4325426586,51878965⟩,
  ⟨287,288,0,.geometry,3706694865,41971420⟩,
  ⟨288,290,0,.geometry,4188052301,44899163⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 64650799670 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3319196321,33678713⟩,
  ⟨291,320,0,.geometry,4442436863,42597266⟩,
  ⟨320,322,0,.geometry,3706157891,33516074⟩,
  ⟨322,323,0,.geometry,3744871707,32050056⟩,
  ⟨323,325,0,.geometry,4455540505,35980648⟩,
  ⟨325,326,0,.geometry,4356091652,33069544⟩,
  ⟨326,327,11,.geometry,4095420203,29456238⟩,
  ⟨327,328,11,.geometry,3850194709,26247067⟩,
  ⟨328,330,11,.geometry,3909313208,25256893⟩,
  ⟨330,331,11,.geometry,3952555139,24149865⟩,
  ⟨331,332,11,.geometry,3853323170,22256785⟩,
  ⟨332,334,11,.geometry,4399252005,24056528⟩,
  ⟨334,335,11,.geometry,4099072705,21202710⟩,
  ⟨335,336,11,.geometry,3991998529,19516114⟩,
  ⟨336,340,11,.geometry,3886661034,17942350⟩,
  ⟨340,341,11,.geometry,4439009911,19377249⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 64941449652 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4264500942,17577732⟩,
  ⟨345,349,11,.geometry,3845854219,14947394⟩,
  ⟨349,352,11,.geometry,4181046017,15349882⟩,
  ⟨352,384,11,.geometry,4255548808,14750211⟩,
  ⟨384,389,11,.geometry,3909747914,12739849⟩,
  ⟨389,394,11,.geometry,4326774487,13318570⟩,
  ⟨394,398,11,.geometry,4409170531,12757791⟩,
  ⟨398,402,11,.geometry,4447349811,12115804⟩,
  ⟨402,407,11,.geometry,4399767595,11268108⟩,
  ⟨407,411,11,.geometry,4100784165,9897128⟩,
  ⟨411,418,11,.geometry,4418151845,10013661⟩,
  ⟨418,452,11,.geometry,4235175607,9033259⟩,
  ⟨452,458,11,.geometry,4720888190,9447087⟩,
  ⟨458,463,11,.geometry,4304928924,8081795⟩,
  ⟨463,470,11,.geometry,4443978469,7829352⟩,
  ⟨470,475,11,.geometry,5049272004,8330718⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 69500397869 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,10,.geometry,4571905258,7105938⟩,
  ⟨482,516,10,.geometry,4672257524,6845520⟩,
  ⟨516,522,10,.geometry,4577431310,6329214⟩,
  ⟨522,528,10,.geometry,4638636389,6048253⟩,
  ⟨528,533,10,.geometry,5132828691,6298824⟩,
  ⟨533,540,10,.geometry,4538036794,5243682⟩,
  ⟨540,546,10,.geometry,4674342302,5086725⟩,
  ⟨546,581,10,.geometry,4928483570,5045039⟩,
  ⟨581,586,10,.geometry,3444862454,3345445⟩,
  ⟨586,589,10,.off,1522787215,0⟩,
  ⟨589,596,10,.off,4898177569,0⟩,
  ⟨596,604,10,.off,5128870981,0⟩,
  ⟨604,611,10,.off,5093494142,0⟩,
  ⟨611,647,10,.off,4940281772,0⟩,
  ⟨647,654,10,.off,5086597910,0⟩,
  ⟨654,662,10,.off,5064844131,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 69975 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 69975 72965186652 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨662,674,10,.off,5445216968,0⟩,
  ⟨674,716,10,.off,5308258011,0⟩,
  ⟨716,728,10,.off,5511189895,0⟩,
  ⟨728,769,10,.off,5486856839,0⟩,
  ⟨769,772,10,.off,1044338695,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 85837 69975 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 69975 85837 22795860408 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M39_152 (atoms : Atoms) : Ideal.Paid params 39 152 157452279119 [] :=
  Ideal.Paid.append (o := params) (a := 39) (b := 75) (c := 152)
    (x := 86295927226) (y := 71156351893) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M23_152 (atoms : Atoms) : Ideal.Paid params 23 152 231724735465 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 152)
    (x := 74272456346) (y := 157452279119) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M39_152 atoms)

private theorem M321_1491 (atoms : Atoms) : Ideal.Paid params 321 1491 127442620809 [] :=
  Ideal.Paid.append (o := params) (a := 321) (b := 689) (c := 1491)
    (x := 64667688735) (y := 62774932074) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M152_1491 (atoms : Atoms) : Ideal.Paid params 152 1491 197037771752 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 1491)
    (x := 69595150943) (y := 127442620809) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M321_1491 atoms)

private theorem M23_1491 (atoms : Atoms) : Ideal.Paid params 23 1491 428762507217 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 152) (c := 1491)
    (x := 231724735465) (y := 197037771752) (xs := []) (ys := [])
    (by decide) (by decide) (M23_152 atoms) (M152_1491 atoms)

private theorem M3245_15427 (atoms : Atoms) : Ideal.Paid params 3245 15427 129592249322 [] :=
  Ideal.Paid.append (o := params) (a := 3245) (b := 7073) (c := 15427)
    (x := 64650799670) (y := 64941449652) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1491_15427 (atoms : Atoms) : Ideal.Paid params 1491 15427 192089823895 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 15427)
    (x := 62497574573) (y := 129592249322) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M3245_15427 atoms)

private theorem M33664_85837 (atoms : Atoms) : Ideal.Paid params 33664 85837 95761047060 [] :=
  Ideal.Paid.append (o := params) (a := 33664) (b := 69975) (c := 85837)
    (x := 72965186652) (y := 22795860408) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M15427_85837 (atoms : Atoms) : Ideal.Paid params 15427 85837 165261444929 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 85837)
    (x := 69500397869) (y := 95761047060) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M33664_85837 atoms)

private theorem M1491_85837 (atoms : Atoms) : Ideal.Paid params 1491 85837 357351268824 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 15427) (c := 85837)
    (x := 192089823895) (y := 165261444929) (xs := []) (ys := [])
    (by decide) (by decide) (M1491_15427 atoms) (M15427_85837 atoms)

private theorem M23_85837 (atoms : Atoms) : Ideal.Paid params 23 85837 786113776041 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 1491) (c := 85837)
    (x := 428762507217) (y := 357351268824) (xs := []) (ys := [])
    (by decide) (by decide) (M23_1491 atoms) (M1491_85837 atoms)

private theorem budget : ticks 213738626003 ≤ params.sharpMainLo - ticks 786113776041 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 213738626003 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 786113776041) (amount := 213738626003)
    valid logRange (M23_85837 atoms) budget

end Ideal.G109
