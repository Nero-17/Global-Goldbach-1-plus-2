import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G056 and Blocks.VerifiedGroups.V056. -/
namespace Ideal.G056

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨26828784569406,27714134460196,23,38923⟩
def heads : Array DesignQuote := #[
  ⟨1,4,83396909459629379455,27826863329194042140,6206063226961496660592774⟩,
  ⟨1,5,161570187314230624353,44077459367896599558,5764945987790213809717307⟩,
  ⟨1,6,276855795799662542078,65933598085117904310,5491149080718383074691155⟩,
  ⟨2,5,207955349623607533780,49847333916469642416,5658469412817835190540470⟩,
  ⟨2,6,378956732837923026167,78317830403376342027,5324779432324041482227348⟩,
  ⟨2,7,611164167245935390492,114909060135466145471,5056686627482873887514241⟩,
  ⟨3,7,878319750365051686346,143341516837638054451,5010895362353383677778964⟩,
  ⟨4,7,1196781312776790649820,172890821619623416347,5001784643512741162001184⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22906808610,1130883227⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,6,.progression 4,18030430337,745458694⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,6,.progression 2,16838399034,662660027⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,6,.progression 1,14057307443,480350678⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74852298050 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,6,.progression 1,12666974810,400008544⟩,
  ⟨22,24,6,.progression 1,12071169079,368132296⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,6,.progression 1,11035074877,316379822⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 0,9779988106,255408105⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 0,8784749124,212195668⟩,
  ⟨35,66,6,.progression 0,8499604641,200734340⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 0,7741212160,172006163⟩,
  ⟨70,72,6,.progression 11,7306484366,155062513⟩,
  ⟨72,75,6,.progression 11,7109409267,147737174⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 87222331055 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 11,6574952408,128834375⟩,
  ⟨79,80,6,.progression 11,6263098835,118525501⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 11,5845665885,105496101⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5372427620,91893691⟩,
  ⟨84,85,6,.progression 11,10232407868,170108992⟩,
  ⟨85,86,6,.progression 11,9678094259,156079243⟩,
  ⟨86,87,6,.progression 11,4630441490,73032349⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,5,.progression 10,8137012483,120885756⟩,
  ⟨90,91,5,.progression 10,3836214381,54878337⟩,
  ⟨91,92,5,.progression 10,3781688310,53614994⟩,
  ⟨92,93,5,.progression 10,7025690698,95444370⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 72546487946 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,5,.progression 10,3360997574,44594819⟩,
  ⟨94,95,5,.progression 10,3241666732,42246383⟩,
  ⟨95,96,5,.progression 10,6226351832,79643285⟩,
  ⟨96,97,5,.progression 10,5891934430,73634905⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,5,.progression 10,10916200064,132837858⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,5,.progression 10,2530701963,30173952⟩,
  ⟨129,130,5,.progression 10,7104837475,83681803⟩,
  ⟨130,131,5,.progression 10,6783624942,79451908⟩,
  ⟨131,132,5,.progression 9,2147632548,24921124⟩,
  ⟨132,133,5,.progression 9,4156074645,47568930⟩,
  ⟨133,134,5,.progression 9,5969605592,67210295⟩,
  ⟨134,135,5,.progression 9,3851718810,42882986⟩,
  ⟨135,136,5,.progression 9,1858150576,20463835⟩,
  ⟨136,137,5,.progression 9,7014593270,76176953⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 71899579489 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 9,1660633458,17859458⟩,
  ⟨138,139,5,.progression 9,4804722131,51445112⟩,
  ⟨139,140,5,.progression 9,4617278518,49292856⟩,
  ⟨140,141,5,.progression 9,4409813906,47037552⟩,
  ⟨141,142,5,.progression 9,4234714984,45237550⟩,
  ⟨142,143,5,.progression 9,4045193943,43398035⟩,
  ⟨143,144,5,.progression 9,5170169076,55821393⟩,
  ⟨144,145,5,.progression 9,6175490151,67306924⟩,
  ⟨145,146,5,.progression 9,3527495601,38954635⟩,
  ⟨146,147,5,.progression 9,3416902422,38120229⟩,
  ⟨147,148,5,.progression 9,3277315339,37123182⟩,
  ⟨148,149,5,.progression 9,3137328025,36189775⟩,
  ⟨149,150,4,.progression 9,5043565261,59161487⟩,
  ⟨150,151,4,.progression 9,5782778692,69509692⟩,
  ⟨151,152,4,.progression 9,4591562434,56770524⟩,
  ⟨152,153,4,.progression 9,4422138030,55975503⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 69086305878 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,4,.progression 9,3383849085,44114136⟩,
  ⟨154,155,4,.progression 9,4853429662,65293301⟩,
  ⟨155,156,4,.progression 9,3121769204,43117506⟩,
  ⟨156,157,4,.progression 9,5204325192,74612619⟩,
  ⟨157,158,4,.progression 9,3575690276,52883771⟩,
  ⟨158,159,4,.progression 9,4137754905,63062533⟩,
  ⟨159,160,3,.progression 9,3955818865,62661026⟩,
  ⟨160,161,3,.progression 9,4413430171,72739178⟩,
  ⟨161,162,3,.progression 9,5425177926,93146887⟩,
  ⟨162,163,3,.progression 9,4607997772,82541626⟩,
  ⟨163,192,3,.progression 9,3319251223,61783154⟩,
  ⟨192,193,3,.progression 9,4231933008,82259962⟩,
  ⟨193,194,1,.progression 9,4059076391,82206656⟩,
  ⟨194,195,1,.progression 9,4407107599,92473485⟩,
  ⟨195,196,1,.progression 9,2794729579,61683366⟩,
  ⟨196,197,1,.progression 9,6228824975,144091018⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 68898836057 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,1,.progression 9,3833622651,92776767⟩,
  ⟨198,199,1,.progression 9,5315288850,134267314⟩,
  ⟨199,200,1,.progression 9,3904545940,103551032⟩,
  ⟨200,201,1,.progression 8,3757256059,103715814⟩,
  ⟨201,202,1,.progression 8,3960829490,114075283⟩,
  ⟨202,256,1,.progression 8,3805376687,114128368⟩,
  ⟨256,257,1,.progression 8,4983001989,155782910⟩,
  ⟨257,258,1,.progression 8,3521027303,114392485⟩,
  ⟨258,260,0,.geometry,4584967588,150646445⟩,
  ⟨260,261,0,.geometry,4974179999,154788673⟩,
  ⟨261,262,0,.geometry,3645343999,107526772⟩,
  ⟨262,264,0,.geometry,3756531395,104766515⟩,
  ⟨264,265,0,.geometry,5924368113,156760723⟩,
  ⟨265,266,0,.geometry,3695837272,92294074⟩,
  ⟨266,267,0,.geometry,4252903653,100487164⟩,
  ⟨267,269,0,.geometry,3396286961,75801293⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 69187129581 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,0,.geometry,4576283701,96972774⟩,
  ⟨270,271,0,.geometry,4590257410,91623398⟩,
  ⟨271,273,0,.geometry,4419082835,83648034⟩,
  ⟨273,274,0,.geometry,4621541067,82398425⟩,
  ⟨274,275,0,.geometry,4255192566,71613468⟩,
  ⟨275,277,0,.geometry,4273374454,67994132⟩,
  ⟨277,278,11,.geometry,4273002686,64095121⟩,
  ⟨278,279,11,.geometry,4257708784,60526578⟩,
  ⟨279,281,11,.geometry,4696330115,63052274⟩,
  ⟨281,282,11,.geometry,3907873544,49796882⟩,
  ⟨282,283,11,.geometry,4605212872,55462574⟩,
  ⟨283,284,11,.geometry,4282471742,48873174⟩,
  ⟨284,286,11,.geometry,4381063394,47418419⟩,
  ⟨286,287,11,.geometry,4831934022,49339653⟩,
  ⟨287,288,11,.geometry,4143516580,39917062⟩,
  ⟨288,290,11,.geometry,4684679831,42701512⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 71814959083 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,11,.geometry,3715335913,32030271⟩,
  ⟨291,320,11,.geometry,4976249948,40512309⟩,
  ⟨320,322,11,.geometry,4154729060,31875615⟩,
  ⟨322,323,11,.geometry,4201301506,30481363⟩,
  ⟨323,325,11,.geometry,5002689770,34219587⟩,
  ⟨325,326,11,.geometry,4895431748,31450982⟩,
  ⟨326,327,11,.geometry,4625801413,28014540⟩,
  ⟨327,328,11,.geometry,4372592692,24962452⟩,
  ⟨328,330,11,.geometry,4464779271,24020755⟩,
  ⟨330,331,11,.geometry,4541433531,22967925⟩,
  ⟨331,332,11,.geometry,4455134048,21167512⟩,
  ⟨332,334,11,.geometry,5118196749,22879192⟩,
  ⟨334,335,11,.geometry,4800117803,20165060⟩,
  ⟨335,336,11,.geometry,4706516062,18561024⟩,
  ⟨336,340,11,.geometry,4614769668,17064298⟩,
  ⟨340,341,11,.geometry,5307851554,18428999⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 74371732620 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,10,.geometry,5135413958,16717567⟩,
  ⟨345,349,10,.geometry,4632322728,14215967⟩,
  ⟨349,352,10,.geometry,5037216361,14598783⟩,
  ⟨352,384,10,.geometry,5128208769,14028481⟩,
  ⟨384,389,10,.geometry,4712761416,12116512⟩,
  ⟨389,394,10,.geometry,5216778102,12666944⟩,
  ⟨394,398,10,.geometry,5317658379,12133633⟩,
  ⟨398,402,10,.geometry,5365265775,11523086⟩,
  ⟨402,407,10,.geometry,5309500051,10716893⟩,
  ⟨407,411,10,.geometry,4950209460,9413009⟩,
  ⟨411,418,10,.geometry,5335094686,9523877⟩,
  ⟨418,452,10,.geometry,5115840367,8591462⟩,
  ⟨452,458,10,.geometry,5704594503,8985091⟩,
  ⟨458,462,10,.geometry,4284137763,6361897⟩,
  ⟨462,463,10,.off,919077644,0⟩,
  ⟨463,470,10,.off,5373979013,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 32061 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 32061 77699652177 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨470,475,10,.off,6108369714,0⟩,
  ⟨475,482,10,.off,5564090080,0⟩,
  ⟨482,516,10,.off,5731743428,0⟩,
  ⟨516,521,10,.off,5529748321,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 38923 32061 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 32061 38923 22933951543 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 162074629105 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 74852298050) (y := 87222331055) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 140985885367 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 71899579489) (y := 69086305878) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 213532373313 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 72546487946) (y := 140985885367) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 375607002418 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 162074629105) (y := 213532373313) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 141002088664 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 69187129581) (y := 71814959083) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 209900924721 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 68898836057) (y := 141002088664) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_38923 (atoms : Atoms) : Ideal.Paid params 15427 38923 100633603720 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 32061) (c := 38923)
    (x := 77699652177) (y := 22933951543) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_38923 (atoms : Atoms) : Ideal.Paid params 7073 38923 175005336340 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 38923)
    (x := 74371732620) (y := 100633603720) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_38923 atoms)

private theorem M689_38923 (atoms : Atoms) : Ideal.Paid params 689 38923 384906261061 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 38923)
    (x := 209900924721) (y := 175005336340) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_38923 atoms)

private theorem M23_38923 (atoms : Atoms) : Ideal.Paid params 23 38923 760513263479 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 38923)
    (x := 375607002418) (y := 384906261061) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_38923 atoms)

private theorem budget : ticks 239159997993 ≤ params.sharpMainLo - ticks 760513263479 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 239159997993 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 760513263479) (amount := 239159997993)
    valid logRange (M23_38923 atoms) budget

end Ideal.G056
