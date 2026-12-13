import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G150 and Blocks.VerifiedGroups.V150. -/
namespace Ideal.G150

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨350000000000000,354550000000000,29,124373⟩
def heads : Array DesignQuote := #[
  ⟨1,4,24188909292865438154,8071126218358950148,6501588061774529436151512⟩,
  ⟨1,5,46862745389579741037,12784579193647313423,6039465380913104549758390⟩,
  ⟨1,6,80300847890248411439,19123908644681213244,5752630613481875309928176⟩,
  ⟨2,5,60316621407261925262,14458119800603631170,5927918526912070956491085⟩,
  ⟨2,6,109914903946716065560,22715930532871474358,5578338654105260320448012⟩,
  ⟨2,7,177265726563470254473,33329143749138755260,5297479610995515023114261⟩,
  ⟨2,8,265335161354803680255,46494554536601502324,5089415755074755934373784⟩,
  ⟨3,8,400322468048701895357,60629537205242480465,5021796510921802534559012⟩,
  ⟨4,8,592395847818821272812,78203478916476808706,5005687708615782058258572⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17962088633,684061894⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16770825089,605182658⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13991381893,439170711⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12601776590,365190256⟩,
  ⟨22,24,8,.progression 5,12006259346,335828124⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 4,10970626108,286311859⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 87018703161 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 4,9716015469,231263710⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 3,8721074736,190950792⟩,
  ⟨35,66,8,.progression 3,8435991965,179919147⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 1,7675674343,152027477⟩,
  ⟨70,72,7,.progression 1,7239503092,137026411⟩,
  ⟨72,75,7,.progression 1,7041751831,130553205⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 1,6505447716,113847055⟩,
  ⟨79,80,7,.progression 1,6192487837,104733928⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 0,5773534900,92637976⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68634441590 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 0,5298526691,79585753⟩,
  ⟨84,85,7,.progression 0,10082627818,146025059⟩,
  ⟨85,86,7,.progression 0,9526134818,132524547⟩,
  ⟨86,87,7,.progression 0,4553619867,61436813⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 12,7987953590,98168711⟩,
  ⟨90,91,7,.progression 12,3762958962,44179659⟩,
  ⟨91,92,7,.progression 12,3708724112,43065071⟩,
  ⟨92,93,7,.progression 12,6882645824,75723256⟩,
  ⟨93,94,7,.progression 12,3290272531,35095893⟩,
  ⟨94,95,7,.progression 12,3171558658,33016465⟩,
  ⟨95,96,7,.progression 12,6087446178,61733728⟩,
  ⟨96,97,7,.progression 12,5754712621,56399524⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 12,10645986258,99950771⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81720073178 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 12,2464083623,22276182⟩,
  ⟨129,130,7,.progression 12,6907206169,60694564⟩,
  ⟨130,131,7,.progression 11,6587411662,56273562⟩,
  ⟨131,132,7,.progression 11,2082714614,17197912⟩,
  ⟨132,133,7,.progression 11,4026814379,32576883⟩,
  ⟨133,134,7,.progression 11,5776783509,45545382⟩,
  ⟨134,135,7,.progression 11,3723671922,28819400⟩,
  ⟨135,136,7,.progression 11,1794385059,13623683⟩,
  ⟨136,137,7,.progression 11,6761059484,49916916⟩,
  ⟨137,138,6,.progression 11,1596396403,11520906⟩,
  ⟨138,139,6,.progression 11,4610031640,32831558⟩,
  ⟨139,140,6,.progression 11,4420457266,31079791⟩,
  ⟨140,141,6,.progression 11,4210587451,29237378⟩,
  ⟨141,142,6,.progression 11,4033413016,27760711⟩,
  ⟨142,143,6,.progression 11,3841597149,26244578⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 63322212752 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4895936498,33300091⟩,
  ⟨144,145,6,.progression 10,5829053759,39252216⟩,
  ⟨145,146,6,.progression 10,3317318138,21886738⟩,
  ⟨146,147,6,.progression 10,3205244355,20903232⟩,
  ⟨147,148,6,.progression 10,3063752029,19715145⟩,
  ⟨148,149,6,.progression 10,2921802503,18585888⟩,
  ⟨149,150,6,.progression 10,4682129792,29557234⟩,
  ⟨150,151,6,.progression 10,5360104282,33611704⟩,
  ⟨151,152,6,.progression 10,4248617695,26531753⟩,
  ⟨152,153,6,.progression 10,4086080512,25488608⟩,
  ⟨153,154,6,.progression 10,3121232216,19492862⟩,
  ⟨154,155,6,.progression 10,4468463257,28015498⟩,
  ⟨155,156,6,.progression 10,2869691025,18083016⟩,
  ⟨156,157,6,.progression 10,4773515327,30373066⟩,
  ⟨157,158,6,.progression 10,3273590661,21040247⟩,
  ⟨158,159,6,.progression 10,3781277943,24578228⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 64308225518 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3611780866,23851764⟩,
  ⟨160,161,6,.progression 10,4032393553,27099996⟩,
  ⟨161,162,6,.progression 10,4960412889,34003117⟩,
  ⟨162,163,6,.progression 10,4216500666,29552646⟩,
  ⟨163,192,6,.progression 10,3039425867,21764776⟩,
  ⟨192,193,5,.progression 10,3872435469,28493860⟩,
  ⟨193,194,5,.progression 10,3712052585,28065193⟩,
  ⟨194,195,5,.progression 10,4029370391,31208143⟩,
  ⟨195,196,5,.progression 10,2554285303,20505064⟩,
  ⟨196,197,5,.progression 10,5690960583,47292253⟩,
  ⟨197,198,5,.progression 10,3501367064,30111295⟩,
  ⟨198,199,5,.progression 10,4852940037,43154529⟩,
  ⟨199,200,5,.progression 10,3563441878,32947048⟩,
  ⟨200,201,5,.progression 10,3427773671,32773522⟩,
  ⟨201,202,5,.progression 10,3611964128,35875971⟩,
  ⟨202,256,4,.progression 10,3465129104,35743842⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 62644677073 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,4,.progression 10,4524255059,48599383⟩,
  ⟨257,258,4,.progression 10,3187944431,35568303⟩,
  ⟨258,260,4,.progression 10,4147063359,48425870⟩,
  ⟨260,261,4,.progression 10,4500163024,54840935⟩,
  ⟨261,262,4,.progression 10,3298742442,41930852⟩,
  ⟨262,264,4,.progression 10,3400223307,45174809⟩,
  ⟨264,265,4,.progression 10,5363748447,74279362⟩,
  ⟨265,266,4,.progression 10,3347019808,48511558⟩,
  ⟨266,267,2,.progression 10,3851395803,58316329⟩,
  ⟨267,269,3,.progression 10,3068497710,48702838⟩,
  ⟨269,270,3,.progression 9,4124229312,68328283⟩,
  ⟨270,271,3,.progression 9,4124437510,71565576⟩,
  ⟨271,273,3,.progression 9,3959717976,71587855⟩,
  ⟨273,274,3,.progression 9,4127859615,78163598⟩,
  ⟨274,275,3,.progression 9,3788504999,75003861⟩,
  ⟨275,277,1,.geometry,3789856202,77097642⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 63549756058 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,1,.geometry,3775725365,72676597⟩,
  ⟨278,279,1,.geometry,3762237086,68630264⟩,
  ⟨279,281,1,.geometry,4149834268,71494105⟩,
  ⟨281,282,1,.geometry,3453132085,56463989⟩,
  ⟨282,283,1,.geometry,4069317973,62888226⟩,
  ⟨283,284,1,.geometry,3784114518,55416589⟩,
  ⟨284,286,1,.geometry,3871201331,53767050⟩,
  ⟨286,287,1,.geometry,4269545042,55945496⟩,
  ⟨287,288,1,.geometry,3661189173,45261347⟩,
  ⟨288,290,1,.geometry,4139272381,48418579⟩,
  ⟨290,291,0,.geometry,3280309301,36318613⟩,
  ⟨291,320,0,.geometry,4378329468,45936243⟩,
  ⟨320,322,0,.geometry,3641938840,36143222⟩,
  ⟨322,323,0,.geometry,3669473824,34562289⟩,
  ⟨323,325,0,.geometry,4352293941,38800976⟩,
  ⟨325,326,0,.geometry,4240666270,35661684⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 63316966135 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,0,.geometry,3990385452,31765148⟩,
  ⟨327,328,0,.geometry,3755789356,28304426⟩,
  ⟨328,330,0,.geometry,3818023385,27236635⟩,
  ⟨330,331,0,.geometry,3865217531,26042831⟩,
  ⟨331,332,0,.geometry,3773213633,24001360⟩,
  ⟨332,334,0,.geometry,4313573521,25942170⟩,
  ⟨334,335,0,.geometry,4024882707,22864656⟩,
  ⟨335,336,0,.geometry,3925493222,21045855⟩,
  ⟨336,340,0,.geometry,3827767212,19348731⟩,
  ⟨340,341,12,.geometry,4365746880,20896098⟩,
  ⟨341,345,12,.geometry,4181742154,18955525⟩,
  ⟨345,349,12,.geometry,3759455523,16119010⟩,
  ⟨349,352,12,.geometry,4074371245,16553041⟩,
  ⟨352,384,12,.geometry,4133542127,15906362⟩,
  ⟨384,389,12,.geometry,3784057216,13738420⟩,
  ⟨389,394,12,.geometry,4173471778,14362497⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 64109815707 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,12,.geometry,4236845652,13757757⟩,
  ⟨398,402,12,.geometry,4257362522,13065445⟩,
  ⟨402,407,12,.geometry,4195064597,12151301⟩,
  ⟨407,411,12,.geometry,3894698120,10672858⟩,
  ⟨411,418,12,.geometry,4178350356,10798518⟩,
  ⟨418,452,12,.geometry,3988559399,9741268⟩,
  ⟨452,458,12,.geometry,4426070717,10187524⟩,
  ⟨458,463,12,.geometry,4017628265,8715217⟩,
  ⟨463,470,12,.geometry,4128182547,8442981⟩,
  ⟨470,475,12,.geometry,4667626017,8983634⟩,
  ⟨475,482,12,.geometry,4229084985,7662854⟩,
  ⟨482,516,12,.geometry,4332487597,7382018⟩,
  ⟨516,522,12,.geometry,4254970295,6825240⟩,
  ⟨522,528,12,.geometry,4322808142,6522251⟩,
  ⟨528,533,12,.geometry,4796150963,6792448⟩,
  ⟨533,540,12,.geometry,4251844997,5654608⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 68325091093 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,4391571285,5485340⟩,
  ⟨546,581,12,.geometry,4643506592,5440377⟩,
  ⟨581,589,12,.geometry,4694893393,5157212⟩,
  ⟨589,596,11,.geometry,4625324376,4776818⟩,
  ⟨596,604,11,.geometry,4822058776,4697546⟩,
  ⟨604,611,11,.geometry,4767735886,4384317⟩,
  ⟨611,647,11,.geometry,4602741101,3986225⟩,
  ⟨647,654,11,.geometry,4716851429,3850732⟩,
  ⟨654,662,11,.geometry,4674216570,3596501⟩,
  ⟨662,665,11,.geometry,1180670273,873827⟩,
  ⟨665,674,11,.off,3818666814,0⟩,
  ⟨674,716,11,.off,4849492968,0⟩,
  ⟨716,728,11,.off,5008547325,0⟩,
  ⟨728,769,11,.off,4960144548,0⟩,
  ⟨769,782,11,.off,4935728155,0⟩,
  ⟨782,795,11,.off,5197251345,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 71931649731 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,11,.off,5087771201,0⟩,
  ⟨837,852,11,.off,5163491834,0⟩,
  ⟨852,866,11,.off,5230682276,0⟩,
  ⟨866,910,11,.off,5269391815,0⟩,
  ⟨910,924,11,.off,5314759027,0⟩,
  ⟨924,964,11,.off,4450026170,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 124373 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 124373 30516122323 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 150354514768 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68634441590) (y := 81720073178) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 237373217929 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 87018703161) (y := 150354514768) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 126952902591 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 64308225518) (y := 62644677073) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 190275115343 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 63322212752) (y := 126952902591) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 427648333272 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 237373217929) (y := 190275115343) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 127426781842 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 63316966135) (y := 64109815707) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 190976537900 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 63549756058) (y := 127426781842) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_124373 (atoms : Atoms) : Ideal.Paid params 45110 124373 102447772054 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 124373)
    (x := 71931649731) (y := 30516122323) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_124373 (atoms : Atoms) : Ideal.Paid params 20670 124373 170772863147 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 124373)
    (x := 68325091093) (y := 102447772054) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_124373 atoms)

private theorem M1996_124373 (atoms : Atoms) : Ideal.Paid params 1996 124373 361749401047 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 124373)
    (x := 190976537900) (y := 170772863147) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_124373 atoms)

private theorem M29_124373 (atoms : Atoms) : Ideal.Paid params 29 124373 789397734319 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 124373)
    (x := 427648333272) (y := 361749401047) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_124373 atoms)

private theorem budget : ticks 210397805231 ≤ params.sharpMainLo - ticks 789397734319 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 210397805231 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 789397734319) (amount := 210397805231)
    valid logRange (M29_124373 atoms) budget

end Ideal.G150
