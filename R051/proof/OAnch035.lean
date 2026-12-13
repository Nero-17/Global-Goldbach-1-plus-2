import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G035 and Blocks.VerifiedGroups.V035. -/
namespace Ideal.G035

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨13153238385371,13810900304639,19,30701⟩
def heads : Array DesignQuote := #[
  ⟨1,4,112489654032598827936,37534001512235390811,5861282996456430995556887⟩,
  ⟨1,5,217933380928862406970,59453464337622200405,5444672195237714086558971⟩,
  ⟨1,6,373435963767595084281,88933910407271651061,5186086180688165660284402⟩,
  ⟨2,5,280499694402855347933,67236105071130326058,5344110967357334143007750⟩,
  ⟨2,6,511154155630621878156,105638265082910531519,5028959262125071998485619⟩,
  ⟨3,6,683103573907163004669,124220551264656989764,5003370021101939602135532⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3584,0,12,.progression 4,27898002663,1582052396⟩,
  ⟨0,1,6,.geometry,0,0⟩,
  ⟨1,2,6,.geometry,0,0⟩,
  ⟨2,3,6,.geometry,0,0⟩,
  ⟨3,4,5,.progression 4,22848080223,1109720934⟩,
  ⟨4,5,6,.geometry,0,0⟩,
  ⟨5,6,6,.geometry,0,0⟩,
  ⟨6,7,6,.geometry,0,0⟩,
  ⟨7,8,6,.geometry,0,0⟩,
  ⟨8,9,6,.geometry,0,0⟩,
  ⟨9,10,5,.progression 3,17977823856,730663901⟩,
  ⟨10,11,6,.geometry,0,0⟩,
  ⟨11,12,5,.progression 1,16787445701,647393907⟩,
  ⟨12,13,6,.geometry,0,0⟩,
  ⟨13,14,6,.geometry,0,0⟩,
  ⟨14,15,6,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 35 19 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 19 35 89581183581 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨15,16,6,.geometry,0,0⟩,
  ⟨16,17,6,.geometry,0,0⟩,
  ⟨17,18,5,.progression 1,14010169465,472892491⟩,
  ⟨18,19,6,.geometry,0,0⟩,
  ⟨19,20,6,.geometry,0,0⟩,
  ⟨20,22,5,.progression 0,12621716076,396175130⟩,
  ⟨22,24,5,.progression 0,12026708917,363694504⟩,
  ⟨24,25,6,.geometry,0,0⟩,
  ⟨25,27,5,.progression 0,10991991573,310943501⟩,
  ⟨27,28,6,.geometry,0,0⟩,
  ⟨28,29,6,.geometry,0,0⟩,
  ⟨29,31,5,.progression 0,9738548747,253441482⟩,
  ⟨31,32,6,.geometry,0,0⟩,
  ⟨32,33,6,.geometry,0,0⟩,
  ⟨33,35,5,.progression 9,8744590283,211458806⟩,
  ⟨35,66,5,.progression 9,8459805774,199472659⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 63 35 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 35 63 78801609408 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨66,67,6,.geometry,0,0⟩,
  ⟨67,70,5,.progression 9,7702366110,169416329⟩,
  ⟨70,72,5,.progression 9,7268177852,153459280⟩,
  ⟨72,75,5,.progression 9,7071342378,146579103⟩,
  ⟨75,76,6,.geometry,0,0⟩,
  ⟨76,79,5,.progression 9,6537532282,128833741⟩,
  ⟨79,80,5,.progression 9,6226049616,119164702⟩,
  ⟨80,81,6,.geometry,0,0⟩,
  ⟨81,82,5,.progression 9,5809104235,106954507⟩,
  ⟨82,83,6,.geometry,0,0⟩,
  ⟨83,84,5,.progression 9,5336408073,94224244⟩,
  ⟨84,85,4,.progression 9,10160214849,175665909⟩,
  ⟨85,86,4,.progression 8,9603454835,162153752⟩,
  ⟨86,87,4,.progression 8,4592191117,75352978⟩,
  ⟨87,88,6,.geometry,0,0⟩,
  ⟨88,89,6,.geometry,0,0⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 127 63 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 63 127 71638645892 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨89,90,4,.progression 8,8064728644,122778785⟩,
  ⟨90,91,4,.progression 8,3801293081,56182532⟩,
  ⟨91,92,4,.progression 8,3747052262,55001487⟩,
  ⟨92,93,4,.progression 8,6959233395,98994444⟩,
  ⟨93,94,4,.progression 8,3328561111,46580443⟩,
  ⟨94,95,4,.progression 8,3209851255,44392789⟩,
  ⟨95,96,4,.progression 8,6164055249,84273531⟩,
  ⟨96,97,4,.progression 8,5831370824,78691116⟩,
  ⟨97,98,6,.geometry,0,0⟩,
  ⟨98,99,4,.progression 8,10799546718,144010463⟩,
  ⟨99,128,6,.geometry,0,0⟩,
  ⟨128,129,4,.progression 7,2502556206,33097263⟩,
  ⟨129,130,4,.progression 7,7022888150,90528213⟩,
  ⟨130,131,4,.progression 7,6703307963,85096653⟩,
  ⟨131,132,4,.progression 7,2121434987,26550318⟩,
  ⟨132,133,4,.progression 7,4104380586,50991401⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 266 127 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 127 266 75377429869 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨133,134,4,.progression 7,5893392624,72648734⟩,
  ⟨134,135,4,.progression 7,3801550395,46653059⟩,
  ⟨135,136,4,.progression 7,1833403833,22423780⟩,
  ⟨136,137,4,.progression 7,6917679326,84466242⟩,
  ⟨137,138,4,.progression 7,1636863299,20029231⟩,
  ⟨138,139,4,.progression 7,4734279158,58136404⟩,
  ⟨139,140,4,.progression 7,4547748717,56173733⟩,
  ⟨140,141,4,.progression 7,4341288959,54124903⟩,
  ⟨141,142,4,.progression 7,4167032440,52496843⟩,
  ⟨142,143,4,.progression 7,3978417143,50841177⟩,
  ⟨143,144,4,.progression 7,5082193005,65960253⟩,
  ⟨144,145,4,.progression 7,6066871759,80254350⟩,
  ⟨145,146,4,.progression 7,3463153954,46891654⟩,
  ⟨146,147,4,.progression 7,3353071637,46161983⟩,
  ⟨147,148,4,.progression 7,3214124789,45296962⟩,
  ⟨148,149,4,.progression 7,3074773112,44496230⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 569 266 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 266 569 66952899688 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨149,150,4,.progression 7,4940570795,73181542⟩,
  ⟨150,151,4,.progression 7,5675122496,86577531⟩,
  ⟨151,152,2,.progression 7,4514997366,71201342⟩,
  ⟨152,153,2,.progression 7,4350254378,70562732⟩,
  ⟨153,154,3,.progression 7,3326425980,55927712⟩,
  ⟨154,155,3,.progression 7,4766139508,83224759⟩,
  ⟨155,156,3,.progression 7,3062975568,55181693⟩,
  ⟨156,157,3,.progression 7,5100051571,95979459⟩,
  ⟨157,158,3,.progression 7,3500437857,68288350⟩,
  ⟨158,159,1,.progression 7,4045211895,81705256⟩,
  ⟨159,160,1,.progression 7,3864182554,81489314⟩,
  ⟨160,161,1,.progression 7,4314540152,94909606⟩,
  ⟨161,162,1,.progression 7,5307967564,121911146⟩,
  ⟨162,163,1,.progression 7,4512378874,108340018⟩,
  ⟨163,192,1,.progression 7,3253017115,81283331⟩,
  ⟨192,193,1,.progression 7,4151406526,108481675⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1228 569 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 569 1228 70023925665 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨193,194,1,.progression 7,3987513009,108630345⟩,
  ⟨194,195,1,.progression 7,4336090330,122390546⟩,
  ⟨195,196,1,.progression 7,2755951318,81805724⟩,
  ⟨196,197,1,.progression 7,6155874311,191420509⟩,
  ⟨197,198,1,.progression 6,3797002236,123040096⟩,
  ⟨198,199,0,.progression 6,5267002138,177775380⟩,
  ⟨199,200,0,.progression 6,3863937134,136879597⟩,
  ⟨200,201,0,.progression 6,3713859443,137052647⟩,
  ⟨201,202,0,.geometry,3909816427,149971010⟩,
  ⟨202,256,0,.geometry,3751386345,136456228⟩,
  ⟨256,257,0,.geometry,4905405888,168973686⟩,
  ⟨257,258,0,.geometry,3461540445,113356144⟩,
  ⟨258,260,0,.geometry,4511084145,139075819⟩,
  ⟨260,261,0,.geometry,4903725795,142899903⟩,
  ⟨261,262,0,.geometry,3600974113,99268026⟩,
  ⟨262,264,0,.geometry,3718940357,96719779⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 2671 1228 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1228 2671 68765818873 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨264,265,0,.geometry,5877550217,144720508⟩,
  ⟨265,266,0,.geometry,3675496009,85205310⟩,
  ⟨266,267,0,.geometry,4239598280,92769126⟩,
  ⟨267,269,0,.geometry,3394252466,69979289⟩,
  ⟨269,270,9,.geometry,4565520941,89524676⟩,
  ⟨270,271,9,.geometry,4569708168,84586173⟩,
  ⟨271,273,9,.geometry,4390716675,77223371⟩,
  ⟨273,274,9,.geometry,4581456024,76069748⟩,
  ⟨274,275,9,.geometry,4208768700,66113146⟩,
  ⟨275,277,9,.geometry,4217206935,62771803⟩,
  ⟨277,278,9,.geometry,4209831126,59172267⟩,
  ⟨278,279,9,.geometry,4203190668,55877816⟩,
  ⟨279,281,9,.geometry,4646467621,58209536⟩,
  ⟨281,282,9,.geometry,3874478906,45972234⟩,
  ⟨282,283,9,.geometry,4576535136,51202784⟩,
  ⟨283,284,9,.geometry,4265602218,45119492⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 5821 2671 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 2671 5821 70660897369 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨284,286,9,.geometry,4373995713,43776479⟩,
  ⟨286,287,9,.geometry,4836906122,45550168⟩,
  ⟨287,288,9,.geometry,4159092634,36851281⟩,
  ⟨288,290,9,.geometry,4714828006,39421889⟩,
  ⟨290,291,9,.geometry,3749559922,29570247⟩,
  ⟨291,320,9,.geometry,5036704820,37400853⟩,
  ⟨320,322,9,.geometry,4218209152,29427494⟩,
  ⟨322,323,9,.geometry,4278215507,28140338⟩,
  ⟨323,325,9,.geometry,5110660715,31591477⟩,
  ⟨325,326,9,.geometry,5018605380,29035523⟩,
  ⟨326,327,9,.geometry,4758170464,25863021⟩,
  ⟨327,328,9,.geometry,4513168326,23045350⟩,
  ⟨328,330,9,.geometry,4624509023,22175993⟩,
  ⟨330,331,9,.geometry,4721433025,21204038⟩,
  ⟨331,332,8,.geometry,4620108232,19541913⟩,
  ⟨332,334,8,.geometry,5288445803,21122165⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 12694 5821 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 5821 12694 74506331073 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨334,335,8,.geometry,4941073023,18616489⟩,
  ⟨335,336,8,.geometry,4825772341,17135657⟩,
  ⟨336,340,8,.geometry,4712504585,15753894⟩,
  ⟨340,341,8,.geometry,5398394567,17013824⟩,
  ⟨341,345,8,.geometry,5202590738,15433841⟩,
  ⟨345,349,8,.geometry,4707479777,13124363⟩,
  ⟨349,352,8,.geometry,5134720051,13477813⟩,
  ⟨352,384,8,.geometry,5244100635,12951332⟩,
  ⟨384,389,8,.geometry,4836099557,11186201⟩,
  ⟨389,394,8,.geometry,5370894354,11694404⟩,
  ⟨394,398,8,.geometry,5494692304,11202076⟩,
  ⟨398,402,8,.geometry,5563905916,10638441⟩,
  ⟨402,407,8,.geometry,5526812874,9894181⟩,
  ⟨407,408,8,.geometry,236327517,408792⟩,
  ⟨408,411,8,.off,4935191390,0⟩,
  ⟨411,418,8,.off,5595859737,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 26379 12694 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 12694 26379 77904950674 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨418,452,8,.off,5386621758,0⟩,
  ⟨452,458,8,.off,6031197639,0⟩,
  ⟨458,463,8,.off,5524663612,0⟩,
  ⟨463,465,8,.off,608270517,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 30701 26379 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 26379 30701 17550753526 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M19_63 (atoms : Atoms) : Ideal.Paid params 19 63 168382792989 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 35) (c := 63)
    (x := 89581183581) (y := 78801609408) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M127_569 (atoms : Atoms) : Ideal.Paid params 127 569 142330329557 [] :=
  Ideal.Paid.append (o := params) (a := 127) (b := 266) (c := 569)
    (x := 75377429869) (y := 66952899688) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M63_569 (atoms : Atoms) : Ideal.Paid params 63 569 213968975449 [] :=
  Ideal.Paid.append (o := params) (a := 63) (b := 127) (c := 569)
    (x := 71638645892) (y := 142330329557) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M127_569 atoms)

private theorem M19_569 (atoms : Atoms) : Ideal.Paid params 19 569 382351768438 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 63) (c := 569)
    (x := 168382792989) (y := 213968975449) (xs := []) (ys := [])
    (by decide) (by decide) (M19_63 atoms) (M63_569 atoms)

private theorem M1228_5821 (atoms : Atoms) : Ideal.Paid params 1228 5821 139426716242 [] :=
  Ideal.Paid.append (o := params) (a := 1228) (b := 2671) (c := 5821)
    (x := 68765818873) (y := 70660897369) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M569_5821 (atoms : Atoms) : Ideal.Paid params 569 5821 209450641907 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 1228) (c := 5821)
    (x := 70023925665) (y := 139426716242) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1228_5821 atoms)

private theorem M12694_30701 (atoms : Atoms) : Ideal.Paid params 12694 30701 95455704200 [] :=
  Ideal.Paid.append (o := params) (a := 12694) (b := 26379) (c := 30701)
    (x := 77904950674) (y := 17550753526) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M5821_30701 (atoms : Atoms) : Ideal.Paid params 5821 30701 169962035273 [] :=
  Ideal.Paid.append (o := params) (a := 5821) (b := 12694) (c := 30701)
    (x := 74506331073) (y := 95455704200) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M12694_30701 atoms)

private theorem M569_30701 (atoms : Atoms) : Ideal.Paid params 569 30701 379412677180 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 5821) (c := 30701)
    (x := 209450641907) (y := 169962035273) (xs := []) (ys := [])
    (by decide) (by decide) (M569_5821 atoms) (M5821_30701 atoms)

private theorem M19_30701 (atoms : Atoms) : Ideal.Paid params 19 30701 761764445618 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 569) (c := 30701)
    (x := 382351768438) (y := 379412677180) (xs := []) (ys := [])
    (by decide) (by decide) (M19_569 atoms) (M569_30701 atoms)

private theorem budget : ticks 238017760843 ≤ params.sharpMainLo - ticks 761764445618 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 238017760843 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 761764445618) (amount := 238017760843)
    valid logRange (M19_30701 atoms) budget

end Ideal.G035
