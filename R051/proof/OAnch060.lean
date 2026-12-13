import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G060 and Blocks.VerifiedGroups.V060. -/
namespace Ideal.G060

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨30470400000000,31475923200000,23,44921⟩
def heads : Array DesignQuote := #[
  ⟨1,4,78254817658456989567,26111130519913632168,6206063065363531827139191⟩,
  ⟨1,5,151608087620131913403,41359756610939309746,5764945837678378829621945⟩,
  ⟨1,6,259785413048401633928,61868302038981709814,5491148937735870072542274⟩,
  ⟨2,5,195133247372434665102,46773875537640561560,5658469265478514312979851⟩,
  ⟨2,6,355591037670607571534,73488954450485266912,5324779293673581765289003⟩,
  ⟨2,7,573481030630226610592,107824063086907129684,5056686495813208607315159⟩,
  ⟨3,7,824164407014074509165,134503447650287823618,5010895231876064492271163⟩,
  ⟨4,7,1122990364819070878582,162230818313931892772,5001784513272653465921579⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22896238414,1122772871⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,6,.progression 4,18022144585,739928129⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,6,.progression 4,16830049249,657746843⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,6,.progression 1,14048788840,477419036⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74795087967 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,6,.progression 1,12658358656,397018914⟩,
  ⟨22,24,6,.progression 1,12062507966,365115901⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,6,.progression 1,11026330044,313313516⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 0,9771130671,253544536⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 0,8775791615,210294273⟩,
  ⟨35,66,6,.progression 0,8490615231,198821057⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 0,7732135756,170059892⟩,
  ⟨70,72,6,.progression 11,7297354991,153993508⟩,
  ⟨72,75,6,.progression 11,7100253558,146662346⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 87123302431 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 11,6565723841,127743189⟩,
  ⟨79,80,6,.progression 11,6253824728,117424081⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 11,5836326655,104380144⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5363009582,90759978⟩,
  ⟨84,85,6,.progression 11,10213479900,167820845⟩,
  ⟨85,86,6,.progression 11,9659062674,153767642⟩,
  ⟨86,87,6,.progression 11,4620884392,71867228⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,5,.progression 11,8122641866,119291261⟩,
  ⟨90,91,5,.progression 10,3828985533,54214646⟩,
  ⟨91,92,5,.progression 10,3774448204,52949456⟩,
  ⟨92,93,5,.progression 10,7011101033,94094643⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 72403801521 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,5,.progression 10,3353669587,43914338⟩,
  ⟨94,95,5,.progression 10,3234311409,41561280⟩,
  ⟨95,96,5,.progression 10,6211579911,78262709⟩,
  ⟨96,97,5,.progression 10,5877079918,72240276⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,5,.progression 10,10886258337,130009202⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,5,.progression 10,2523159120,29457062⟩,
  ⟨129,130,5,.progression 10,7082058172,81505413⟩,
  ⟨130,131,5,.progression 10,6760739906,77257532⟩,
  ⟨131,132,5,.progression 10,2139964843,24335379⟩,
  ⟨132,133,5,.progression 9,4140688269,46644184⟩,
  ⟨133,134,5,.progression 9,5946425797,65811808⟩,
  ⟨134,135,5,.progression 9,3836214999,41944934⟩,
  ⟨135,136,5,.progression 9,1850370954,19991669⟩,
  ⟨136,137,5,.progression 9,6983295188,74267851⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 71653020047 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 9,1652766547,17377361⟩,
  ⟨138,139,5,.progression 9,4781036111,49989143⟩,
  ⟨139,140,5,.progression 9,4593498504,47826212⟩,
  ⟨140,141,5,.progression 9,4385925059,45558530⟩,
  ⟨141,142,5,.progression 9,4210729617,43747559⟩,
  ⟨142,143,5,.progression 9,4021099152,41895595⟩,
  ⟨143,144,5,.progression 9,5137907045,53802712⟩,
  ⟨144,145,5,.progression 9,6134979586,64762739⟩,
  ⟨145,146,5,.progression 9,3503069933,37414533⟩,
  ⟨146,147,5,.progression 9,3392398407,36571225⟩,
  ⟨147,148,5,.progression 9,3252708700,35562494⟩,
  ⟨148,149,5,.progression 9,3112613190,34616765⟩,
  ⟨149,150,5,.progression 9,5002656727,56522756⟩,
  ⟨150,151,5,.progression 9,5748276447,66318619⟩,
  ⟨151,152,4,.progression 9,4564291197,54089417⟩,
  ⟨152,153,4,.progression 9,4394764366,53277284⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 68628053532 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,4,.progression 9,3361852808,41939280⟩,
  ⟨154,155,4,.progression 9,4820287285,62006268⟩,
  ⟨155,156,4,.progression 9,3099594899,40912882⟩,
  ⟨156,157,4,.progression 9,5165330981,70722862⟩,
  ⟨157,158,4,.progression 9,3547728138,50087121⟩,
  ⟨158,159,4,.progression 9,4104077157,59685950⟩,
  ⟨159,160,4,.progression 9,3927506684,59259552⟩,
  ⟨160,161,2,.progression 9,4388557553,68742768⟩,
  ⟨161,162,3,.progression 9,5394452640,87972268⟩,
  ⟨162,163,3,.progression 9,4580561237,77909038⟩,
  ⟨163,192,3,.progression 9,3298590025,58286675⟩,
  ⟨192,193,3,.progression 9,4204260188,77565217⟩,
  ⟨193,194,3,.progression 9,4033367561,77481567⟩,
  ⟨194,195,1,.progression 9,4380605359,87128805⟩,
  ⟨195,196,1,.progression 9,2776969461,58092869⟩,
  ⟨196,197,1,.progression 9,6187186795,135654280⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 68384376173 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,1,.progression 9,3806733665,87316957⟩,
  ⟨198,199,1,.progression 9,5276282901,126331422⟩,
  ⟨199,200,1,.progression 9,3874396493,97403362⟩,
  ⟨200,201,1,.progression 9,3726984740,97626920⟩,
  ⟨201,202,1,.progression 8,3927381727,107473379⟩,
  ⟨202,256,1,.progression 8,3771787244,107484278⟩,
  ⟨256,257,1,.progression 8,4937001100,146664094⟩,
  ⟨257,258,1,.progression 8,3487159825,107665604⟩,
  ⟨258,260,1,.progression 8,4549811294,147072411⟩,
  ⟨260,261,0,.geometry,4942788559,155425165⟩,
  ⟨261,262,0,.geometry,3621231352,107968923⟩,
  ⟨262,264,0,.geometry,3730443388,105197315⟩,
  ⟨264,265,0,.geometry,5881324400,157405322⟩,
  ⟨265,266,0,.geometry,3667633337,92673585⟩,
  ⟨266,267,0,.geometry,4218908381,100900365⟩,
  ⟨267,269,0,.geometry,3367829153,76112986⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 68608419647 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,0,.geometry,4536279958,97371522⟩,
  ⟨270,271,0,.geometry,4548153466,92000149⟩,
  ⟨271,273,0,.geometry,4376806680,83991990⟩,
  ⟨273,274,0,.geometry,4575211103,82737241⟩,
  ⟨274,275,0,.geometry,4210599832,71907936⟩,
  ⟨275,277,0,.geometry,4226648186,68273716⟩,
  ⟨277,278,0,.geometry,4227593807,64358673⟩,
  ⟨278,279,0,.geometry,4229272458,60775455⟩,
  ⟨279,281,11,.geometry,4664152605,63311535⟩,
  ⟨281,282,11,.geometry,3879863783,50001637⟩,
  ⟨282,283,11,.geometry,4570577172,55690624⟩,
  ⟨283,284,11,.geometry,4248769427,49074130⟩,
  ⟨284,286,11,.geometry,4345031500,47613391⟩,
  ⟨286,287,11,.geometry,4790247383,49542524⟩,
  ⟨287,288,11,.geometry,4106044371,40081188⟩,
  ⟨288,290,11,.geometry,4640401958,42877085⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 71195262485 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,11,.geometry,3678647366,32161967⟩,
  ⟨291,320,11,.geometry,4924881557,40678877⟩,
  ⟨320,322,11,.geometry,4109858055,32006671⟩,
  ⟨322,323,11,.geometry,4153987775,30606685⟩,
  ⟨323,325,11,.geometry,4943852754,34360276⟩,
  ⟨325,326,11,.geometry,4835185334,31580286⟩,
  ⟨326,327,11,.geometry,4566436879,28129714⟩,
  ⟨327,328,11,.geometry,4314121705,25065076⟩,
  ⟨328,330,11,.geometry,4402607039,24119505⟩,
  ⟨330,331,11,.geometry,4475521523,23062344⟩,
  ⟨331,332,11,.geometry,4387774531,21254528⟩,
  ⟨332,334,11,.geometry,5037726669,22973242⟩,
  ⟨334,335,11,.geometry,4721651195,20247949⟩,
  ⟨335,336,11,.geometry,4626541511,18637317⟩,
  ⟨336,340,11,.geometry,4533273892,17134436⟩,
  ⟨340,341,11,.geometry,5210603807,18504743⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 73343195208 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,5039309234,16786273⟩,
  ⟨345,349,11,.geometry,4576489420,14274388⟩,
  ⟨349,352,10,.geometry,4979682797,14658774⟩,
  ⟨352,384,10,.geometry,5067100856,14086125⟩,
  ⟨384,389,10,.geometry,4654037203,12166296⟩,
  ⟨389,394,10,.geometry,5149091981,12718985⟩,
  ⟨394,398,10,.geometry,5245623552,12183478⟩,
  ⟨398,402,10,.geometry,5289533441,11570418⟩,
  ⟨402,407,10,.geometry,5231393094,10760909⟩,
  ⟨407,411,10,.geometry,4874500874,9451665⟩,
  ⟨411,418,10,.geometry,5250145867,9562983⟩,
  ⟨418,452,10,.geometry,5031221558,8626735⟩,
  ⟨452,458,10,.geometry,5606477674,9021973⟩,
  ⟨458,463,10,.geometry,5110887087,7718151⟩,
  ⟨463,468,10,.geometry,3779422604,5403405⟩,
  ⟨468,470,10,.off,1493929207,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 32061 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 32061 76547837007 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨470,475,10,.off,5990786547,0⟩,
  ⟨475,482,10,.off,5453036797,0⟩,
  ⟨482,516,10,.off,5613157268,0⟩,
  ⟨516,522,10,.off,5539097917,0⟩,
  ⟨522,528,10,.off,5655116036,0⟩,
  ⟨528,533,10,.off,6306732389,0⟩,
  ⟨533,538,10,.off,5210905351,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 44921 32061 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 32061 44921 39768832305 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 161918390398 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 74795087967) (y := 87123302431) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 140281073579 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 71653020047) (y := 68628053532) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 212684875100 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 72403801521) (y := 140281073579) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 374603265498 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 161918390398) (y := 212684875100) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 139803682132 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 68608419647) (y := 71195262485) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 208188058305 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 68384376173) (y := 139803682132) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_44921 (atoms : Atoms) : Ideal.Paid params 15427 44921 116316669312 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 32061) (c := 44921)
    (x := 76547837007) (y := 39768832305) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_44921 (atoms : Atoms) : Ideal.Paid params 7073 44921 189659864520 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 44921)
    (x := 73343195208) (y := 116316669312) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_44921 atoms)

private theorem M689_44921 (atoms : Atoms) : Ideal.Paid params 689 44921 397847922825 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 44921)
    (x := 208188058305) (y := 189659864520) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_44921 atoms)

private theorem M23_44921 (atoms : Atoms) : Ideal.Paid params 23 44921 772451188323 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 44921)
    (x := 374603265498) (y := 397847922825) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_44921 atoms)

private theorem budget : ticks 227242065118 ≤ params.sharpMainLo - ticks 772451188323 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 227242065118 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 772451188323) (amount := 227242065118)
    valid logRange (M23_44921 atoms) budget

end Ideal.G060
