import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G041 and Blocks.VerifiedGroups.V041. -/
namespace Ideal.G041

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨16528000000000,17073424000000,23,33725⟩
def heads : Array DesignQuote := #[
  ⟨1,4,106253104123767986740,35453134124400867789,6206063945249167207719353⟩,
  ⟨1,5,205850931421514795157,56157392241669091104,5764946655023123460111850⟩,
  ⟨1,6,352732294119424020695,84003456248826465607,5491149716262130789183055⟩,
  ⟨2,5,264948555313881721024,63508567033867696236,5658470067727181865861763⟩,
  ⟨2,6,482815349872825761702,99781729358980591971,5324780048612222048167294⟩,
  ⟨2,7,778662659369634623938,146401204939885670086,5056687212742083391216182⟩,
  ⟨3,7,1119035773701158178645,182625902241315821853,5010895942312727556784225⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,6,.progression 4,22943362732,1161760502⟩,
  ⟨4,5,7,.geometry,0,0⟩,
  ⟨5,6,7,.geometry,0,0⟩,
  ⟨6,7,7,.geometry,0,0⟩,
  ⟨7,8,7,.geometry,0,0⟩,
  ⟨8,9,7,.geometry,0,0⟩,
  ⟨9,10,6,.progression 3,18067259789,765357445⟩,
  ⟨10,11,7,.geometry,0,0⟩,
  ⟨11,12,6,.progression 3,16875513103,677823060⟩,
  ⟨12,13,7,.geometry,0,0⟩,
  ⟨13,14,7,.geometry,0,0⟩,
  ⟨14,15,7,.geometry,0,0⟩,
  ⟨15,16,7,.geometry,0,0⟩,
  ⟨16,17,7,.geometry,0,0⟩,
  ⟨17,18,6,.progression 1,14095171890,493381566⟩,
  ⟨18,19,7,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 75079630087 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,7,.geometry,0,0⟩,
  ⟨20,22,6,.progression 1,12705272866,413297184⟩,
  ⟨22,24,6,.progression 0,12109666975,380614918⟩,
  ⟨24,25,7,.geometry,0,0⟩,
  ⟨25,27,6,.progression 0,11073944898,324682152⟩,
  ⟨27,28,7,.geometry,0,0⟩,
  ⟨28,29,7,.geometry,0,0⟩,
  ⟨29,31,6,.progression 0,9819358632,263691503⟩,
  ⟨31,32,7,.geometry,0,0⟩,
  ⟨32,33,7,.geometry,0,0⟩,
  ⟨33,35,6,.progression 0,8824564470,220647197⟩,
  ⟨35,66,6,.progression 10,8539561783,208612780⟩,
  ⟨66,67,7,.geometry,0,0⟩,
  ⟨67,70,6,.progression 10,7781555982,176739735⟩,
  ⟨70,72,6,.progression 10,7347063640,159814142⟩,
  ⟨72,75,6,.progression 10,7150105593,152514691⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 87651709141 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,7,.geometry,0,0⟩,
  ⟨76,79,6,.progression 10,6615972581,133684597⟩,
  ⟨79,80,6,.progression 10,6304321428,123421210⟩,
  ⟨80,81,7,.geometry,0,0⟩,
  ⟨81,82,6,.progression 10,5887177948,110456429⟩,
  ⟨82,83,7,.geometry,0,0⟩,
  ⟨83,84,5,.progression 10,5411547351,96932943⟩,
  ⟨84,85,5,.progression 10,10305982549,180279597⟩,
  ⟨85,86,5,.progression 10,9746623885,166354096⟩,
  ⟨86,87,5,.progression 9,4662808149,78185912⟩,
  ⟨87,88,7,.geometry,0,0⟩,
  ⟨88,89,7,.geometry,0,0⟩,
  ⟨89,90,5,.progression 9,8200888621,126720056⟩,
  ⟨90,91,5,.progression 9,3868345980,57828382⟩,
  ⟨91,92,5,.progression 9,3813869948,56573248⟩,
  ⟨92,93,5,.progression 9,7090540484,101443783⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 73139959177 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,5,.progression 9,3393569838,47619495⟩,
  ⟨94,95,5,.progression 9,3274360501,45291603⟩,
  ⟨95,96,5,.progression 9,6292011727,85779821⟩,
  ⟨96,97,5,.progression 9,5957961433,79833902⟩,
  ⟨97,98,7,.geometry,0,0⟩,
  ⟨98,99,5,.progression 9,11049288424,145410976⟩,
  ⟨99,128,7,.geometry,0,0⟩,
  ⟨128,129,5,.progression 9,2564229239,33360466⟩,
  ⟨129,130,5,.progression 8,7206089482,92471151⟩,
  ⟨130,131,5,.progression 8,6885346925,86690116⟩,
  ⟨131,132,5,.progression 8,2181714824,26963525⟩,
  ⟨132,133,5,.progression 8,4224465735,51679341⟩,
  ⟨133,134,5,.progression 8,6072637745,73426442⟩,
  ⟨134,135,5,.progression 8,3920631891,47052542⟩,
  ⟨135,136,5,.progression 8,1892730312,22562570⟩,
  ⟨136,137,5,.progression 8,7153710496,84662733⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 72991553255 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 8,1695601186,20002339⟩,
  ⟨138,139,5,.progression 8,4910004410,57916760⟩,
  ⟨139,140,5,.progression 8,4722978590,55811954⟩,
  ⟨140,141,5,.progression 8,4515997732,53611665⟩,
  ⟨141,142,5,.progression 8,4341327831,51860419⟩,
  ⟨142,143,5,.progression 8,4152293169,50076241⟩,
  ⟨143,144,5,.progression 8,5313570963,64794245⟩,
  ⟨144,145,5,.progression 8,6355556050,78615589⟩,
  ⟨145,146,4,.progression 8,3626993318,45800249⟩,
  ⟨146,147,4,.progression 8,3510302094,45005407⟩,
  ⟨147,148,4,.progression 8,3363007068,44060295⟩,
  ⟨148,149,4,.progression 8,3215273907,43181660⟩,
  ⟨149,150,4,.progression 8,5163657048,70890401⟩,
  ⟨150,151,4,.progression 8,5927542796,83693719⟩,
  ⟨151,152,4,.progression 8,4712780668,68687794⟩,
  ⟨152,153,4,.progression 8,4543811537,67968841⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 70972675945 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,4,.progression 8,3481620586,53781170⟩,
  ⟨154,155,2,.progression 8,4995059253,79903859⟩,
  ⟨155,156,3,.progression 8,3209921054,52916857⟩,
  ⟨156,157,3,.progression 8,5341601928,91902229⟩,
  ⟨157,158,3,.progression 8,3664420436,65314627⟩,
  ⟨158,159,3,.progression 8,4234135373,78071130⟩,
  ⟨159,160,3,.progression 8,4046050475,77780264⟩,
  ⟨160,161,1,.progression 8,4518160550,90502848⟩,
  ⟨161,162,1,.progression 8,5555383143,116147588⟩,
  ⟨162,163,1,.progression 8,4719920431,103133052⟩,
  ⟨163,192,1,.progression 8,3400766476,77324683⟩,
  ⟨192,193,1,.progression 8,4337192153,103127670⟩,
  ⟨193,194,1,.progression 8,4163402904,103209237⟩,
  ⟨194,195,1,.progression 8,4524907690,116230093⟩,
  ⟨195,196,1,.progression 8,2873671719,77642793⟩,
  ⟨196,197,1,.progression 8,6413902975,181591539⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 70948696785 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,1,.progression 8,3953141795,117045115⟩,
  ⟨198,199,1,.progression 7,5488666812,169119166⟩,
  ⟨199,200,1,.progression 7,4038557546,130120751⟩,
  ⟨200,201,0,.progression 7,3887418525,130213298⟩,
  ⟨201,202,0,.progression 7,4090176446,143420134⟩,
  ⟨202,256,0,.progression 7,3922203371,143660726⟩,
  ⟨256,257,0,.geometry,5125667102,180167279⟩,
  ⟨257,258,0,.geometry,3614868959,120865373⟩,
  ⟨258,260,0,.geometry,4707521746,148288836⟩,
  ⟨260,261,0,.geometry,5113712130,152366242⟩,
  ⟨261,262,0,.geometry,3752522549,105843989⟩,
  ⟨262,264,0,.geometry,3872490244,103126933⟩,
  ⟨264,265,0,.geometry,6115693550,154307443⟩,
  ⟨265,266,0,.geometry,3821201232,90849690⟩,
  ⟨266,267,0,.geometry,4404009583,98914564⟩,
  ⟨267,269,0,.geometry,3522779357,74615024⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 71493555510 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,0,.geometry,4754096744,95455181⟩,
  ⟨270,271,0,.geometry,4777405653,90189527⟩,
  ⟨271,273,10,.geometry,4591664197,82338978⟩,
  ⟨273,274,10,.geometry,4788100933,81108930⟩,
  ⟨274,275,10,.geometry,4395824511,70492758⟩,
  ⟨275,277,10,.geometry,4401840425,66930067⟩,
  ⟨277,278,10,.geometry,4391070783,63092079⟩,
  ⟨278,279,10,.geometry,4381065545,59579387⟩,
  ⟨279,281,10,.geometry,4839356236,62065564⟩,
  ⟨281,282,10,.geometry,4032374398,49017612⟩,
  ⟨282,283,10,.geometry,4759165424,54594649⟩,
  ⟨283,284,10,.geometry,4432275485,48108373⟩,
  ⟨284,286,10,.geometry,4541221901,46676389⟩,
  ⟨286,287,10,.geometry,5017227363,48567567⟩,
  ⟨287,288,10,.geometry,4310077159,39292432⟩,
  ⟨288,290,10,.geometry,4881490967,42033319⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 74293800536 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,10,.geometry,3878413183,31529069⟩,
  ⟨291,320,10,.geometry,5204577792,39878391⟩,
  ⟨320,322,10,.geometry,4354176611,31376849⟩,
  ⟨322,323,10,.geometry,4411606754,30004422⟩,
  ⟨323,325,10,.geometry,5264214974,33684165⟩,
  ⟨325,326,10,.geometry,5163221598,30958891⟩,
  ⟨326,327,10,.geometry,4889671386,27576229⟩,
  ⟨327,328,10,.geometry,4632490928,24571904⟩,
  ⟨328,330,10,.geometry,4741129205,23644952⟩,
  ⟨330,331,10,.geometry,4834406432,22608605⟩,
  ⟨331,332,10,.geometry,4754540987,20836372⟩,
  ⟨332,334,10,.geometry,5475878957,22521289⟩,
  ⟨334,335,9,.geometry,5123946448,19849629⟩,
  ⟨335,336,9,.geometry,4999749623,18270699⟩,
  ⟨336,340,9,.geometry,4877685387,16797399⟩,
  ⟨340,341,9,.geometry,5582219162,18140773⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 78600179065 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,9,.geometry,5374289862,16456124⟩,
  ⟨345,349,9,.geometry,4857665370,13993663⟩,
  ⟨349,352,9,.geometry,5292947804,14370511⟩,
  ⟨352,384,9,.geometry,5399827868,13809146⟩,
  ⟨384,389,9,.geometry,4973785180,11927091⟩,
  ⟨389,394,9,.geometry,5517636732,12468939⟩,
  ⟨394,398,9,.geometry,5637846609,11943988⟩,
  ⟨398,402,9,.geometry,5701889086,11343008⟩,
  ⟨402,407,9,.geometry,5656678341,10549439⟩,
  ⟨407,411,9,.geometry,5286727212,9265952⟩,
  ⟨411,415,9,.geometry,2878837639,4797179⟩,
  ⟨415,418,9,.off,2832655041,0⟩,
  ⟨418,452,9,.off,5491963247,0⟩,
  ⟨452,458,9,.off,6140714842,0⟩,
  ⟨458,463,9,.off,5617202908,0⟩,
  ⟨463,470,9,.off,5816936346,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 32061 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 32061 82608529127 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨470,475,9,.off,6631016147,0⟩,
  ⟨475,477,9,.off,155461944,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 33725 32061 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 32061 33725 6786478091 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 162731339228 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 75079630087) (y := 87651709141) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 143964229200 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 72991553255) (y := 70972675945) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 217104188377 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 73139959177) (y := 143964229200) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 379835527605 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 162731339228) (y := 217104188377) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 145787356046 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 71493555510) (y := 74293800536) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 216736052831 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 70948696785) (y := 145787356046) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_33725 (atoms : Atoms) : Ideal.Paid params 15427 33725 89395007218 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 32061) (c := 33725)
    (x := 82608529127) (y := 6786478091) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_33725 (atoms : Atoms) : Ideal.Paid params 7073 33725 167995186283 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 33725)
    (x := 78600179065) (y := 89395007218) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_33725 atoms)

private theorem M689_33725 (atoms : Atoms) : Ideal.Paid params 689 33725 384731239114 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 33725)
    (x := 216736052831) (y := 167995186283) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_33725 atoms)

private theorem M23_33725 (atoms : Atoms) : Ideal.Paid params 23 33725 764566766719 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 33725)
    (x := 379835527605) (y := 384731239114) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_33725 atoms)

private theorem budget : ticks 235017743465 ≤ params.sharpMainLo - ticks 764566766719 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 235017743465 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 764566766719) (amount := 235017743465)
    valid logRange (M23_33725 atoms) budget

end Ideal.G041
