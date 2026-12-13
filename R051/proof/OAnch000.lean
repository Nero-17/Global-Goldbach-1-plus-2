import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G000 and Blocks.VerifiedGroups.V000. -/
namespace Ideal.G000

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2628072000000,2759475600000,19,14384⟩
def heads : Array DesignQuote := #[
  ⟨1,4,251662464801692082439,83969736647282928863,5861287370048037752495345⟩,
  ⟨1,5,487561314369566389269,133007181277257867634,5444676257961289971067980⟩,
  ⟨1,6,835452174836775965711,198959789391954498768,5186090050459170658457891⟩,
  ⟨2,5,627533562127694291109,150418229033518632411,5344114955043799127275168⟩,
  ⟨2,6,1143553148665342013099,236330179077662928230,5028963014650591215031622⟩,
  ⟨3,6,1528235313713153567728,277901810508355165649,5003373754533193991387915⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3584,0,5,.progression 3,28026624966,1711478988⟩,
  ⟨0,1,6,.geometry,0,0⟩,
  ⟨1,2,6,.geometry,0,0⟩,
  ⟨2,3,6,.geometry,0,0⟩,
  ⟨3,4,5,.progression 1,22978606734,1206292106⟩,
  ⟨4,5,6,.geometry,0,0⟩,
  ⟨5,6,6,.geometry,0,0⟩,
  ⟨6,7,6,.geometry,0,0⟩,
  ⟨7,8,6,.geometry,0,0⟩,
  ⟨8,9,6,.geometry,0,0⟩,
  ⟨9,10,5,.progression 0,18112251210,802540031⟩,
  ⟨10,11,6,.geometry,0,0⟩,
  ⟨11,12,5,.progression 0,16922986136,712121231⟩,
  ⟨12,13,6,.geometry,0,0⟩,
  ⟨13,14,6,.geometry,0,0⟩,
  ⟨14,15,6,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 35 19 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 19 35 90472901402 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨15,16,6,.geometry,0,0⟩,
  ⟨16,17,6,.geometry,0,0⟩,
  ⟨17,18,5,.progression 0,14148644578,525002158⟩,
  ⟨18,19,6,.geometry,0,0⟩,
  ⟨19,20,6,.geometry,0,0⟩,
  ⟨20,22,5,.progression 9,12761887066,440902204⟩,
  ⟨22,24,5,.progression 9,12167661510,405158625⟩,
  ⟨24,25,6,.geometry,0,0⟩,
  ⟨25,27,5,.progression 9,11134399623,347127755⟩,
  ⟨27,28,6,.geometry,0,0⟩,
  ⟨28,29,6,.geometry,0,0⟩,
  ⟨29,31,4,.progression 9,9877467825,283909110⟩,
  ⟨31,32,6,.geometry,0,0⟩,
  ⟨32,33,6,.geometry,0,0⟩,
  ⟨33,35,4,.progression 9,8879687674,239350327⟩,
  ⟨35,66,4,.progression 9,8593848904,227554190⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 63 35 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 35 63 80032601549 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨66,67,6,.geometry,0,0⟩,
  ⟨67,70,4,.progression 9,7833632325,198025099⟩,
  ⟨70,72,4,.progression 9,7397891395,182391726⟩,
  ⟨72,75,4,.progression 9,7200381292,175669169⟩,
  ⟨75,76,6,.geometry,0,0⟩,
  ⟨76,79,4,.progression 8,6664759808,155102655⟩,
  ⟨79,80,4,.progression 8,6352258356,143531657⟩,
  ⟨80,81,6,.geometry,0,0⟩,
  ⟨81,82,4,.progression 8,5934001777,128924668⟩,
  ⟨82,83,6,.geometry,0,0⟩,
  ⟨83,84,4,.progression 8,5459881846,113703616⟩,
  ⟨84,85,4,.progression 8,10406430221,212132630⟩,
  ⟨85,86,4,.progression 8,9851202206,196489837⟩,
  ⟨86,87,4,.progression 8,4716675547,92672390⟩,
  ⟨87,88,6,.geometry,0,0⟩,
  ⟨88,89,6,.geometry,0,0⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 127 63 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 63 127 73415758220 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨89,90,4,.progression 8,8317272268,158303513⟩,
  ⟨90,91,4,.progression 8,3928367978,74145197⟩,
  ⟨91,92,4,.progression 8,3874334807,73014133⟩,
  ⟨92,93,4,.progression 7,7215817352,133468873⟩,
  ⟨93,94,4,.progression 7,3457464634,62864825⟩,
  ⟨94,95,4,.progression 7,3339258992,59963938⟩,
  ⟨95,96,4,.progression 7,6424000936,113947679⟩,
  ⟨96,97,4,.progression 7,6092839916,106553058⟩,
  ⟨97,98,6,.geometry,0,0⟩,
  ⟨98,99,4,.progression 7,11326777218,195413353⟩,
  ⟨99,128,6,.geometry,0,0⟩,
  ⟨128,129,4,.progression 7,2635422795,45149542⟩,
  ⟨129,130,4,.progression 7,7424269029,127149074⟩,
  ⟨130,131,4,.progression 7,7106639148,122042030⟩,
  ⟨131,132,4,.progression 7,2256604718,38986372⟩,
  ⟨132,133,4,.progression 7,4375660144,76019436⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 266 127 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 127 266 79161750958 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨133,134,4,.progression 7,6302160783,110498460⟩,
  ⟨134,135,4,.progression 7,4074996127,72041217⟩,
  ⟨135,136,4,.progression 7,1970637940,35202840⟩,
  ⟨136,137,2,.progression 7,7463302197,136135622⟩,
  ⟨137,138,3,.progression 7,1769952001,33077092⟩,
  ⟨138,139,3,.progression 7,5122955574,97541857⟩,
  ⟨139,140,3,.progression 7,4925241888,95868103⟩,
  ⟨140,141,3,.progression 7,4706429880,94154259⟩,
  ⟨141,142,3,.progression 7,4521772903,92823068⟩,
  ⟨142,143,1,.progression 7,4321179473,91504347⟩,
  ⟨143,144,1,.progression 7,5521184687,120595369⟩,
  ⟨144,145,1,.progression 7,6592461524,149112082⟩,
  ⟨145,146,1,.progression 7,3764192623,88574152⟩,
  ⟨146,147,1,.progression 7,3645216486,88085387⟩,
  ⟨147,148,1,.progression 7,3495053603,87536594⟩,
  ⟨148,149,1,.progression 7,3344467078,87069364⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 569 266 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 266 569 73021024580 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨149,150,1,.progression 7,5375240276,144598132⟩,
  ⟨150,151,1,.progression 7,6176333068,172943141⟩,
  ⟨151,152,1,.progression 7,4915837540,143764821⟩,
  ⟨152,153,1,.progression 7,4743720911,143589376⟩,
  ⟨153,154,1,.progression 7,3638717919,114789645⟩,
  ⟨154,155,1,.progression 7,5232348208,172187483⟩,
  ⟨155,156,0,.progression 7,3364169772,114849295⟩,
  ⟨156,157,0,.progression 7,5602365523,201254748⟩,
  ⟨157,158,0,.progression 7,3845678474,143979002⟩,
  ⟨158,159,0,.progression 7,4446260427,173091608⟩,
  ⟨159,160,0,.progression 7,4251994004,173549350⟩,
  ⟨160,161,0,.progression 6,4752859702,202926938⟩,
  ⟨161,162,0,.progression 6,5854109220,260863822⟩,
  ⟨162,163,0,.progression 6,4982902839,231998898⟩,
  ⟨163,192,0,.progression 6,3596410220,174170151⟩,
  ⟨192,193,0,.progression 6,4595844739,232604700⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1228 569 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 569 1228 78175953952 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨193,194,0,.geometry,4420159771,225950299⟩,
  ⟨194,195,0,.geometry,4812066169,234793661⟩,
  ⟨195,196,0,.geometry,3063631439,139923511⟩,
  ⟨196,197,0,.geometry,6854230811,294369242⟩,
  ⟨197,198,9,.geometry,4230010709,171392764⟩,
  ⟨198,199,9,.geometry,5860894260,225414470⟩,
  ⟨199,200,9,.geometry,4301901631,155915390⟩,
  ⟨200,201,9,.geometry,4136741952,142594245⟩,
  ⟨201,202,9,.geometry,4357378188,141989020⟩,
  ⟨202,256,9,.geometry,4183066002,129193569⟩,
  ⟨256,257,9,.geometry,5473023740,159980376⟩,
  ⟨257,258,9,.geometry,3864220747,107322999⟩,
  ⟨258,260,9,.geometry,5039309539,131673840⟩,
  ⟨260,261,9,.geometry,5481567837,135294438⟩,
  ⟨261,262,9,.geometry,4028034636,93984783⟩,
  ⟨262,264,9,.geometry,4163056106,91572196⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 2671 1228 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1228 2671 76850658340 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨264,265,9,.geometry,6584154690,137018303⟩,
  ⟨265,266,9,.geometry,4120722124,80670618⟩,
  ⟨266,267,9,.geometry,4756985569,87831926⟩,
  ⟨267,269,9,.geometry,3811738784,66255009⟩,
  ⟨269,270,9,.geometry,5152432901,84760245⟩,
  ⟨270,271,9,.geometry,5187689096,80084623⟩,
  ⟨271,273,9,.geometry,5011450005,73113711⟩,
  ⟨273,274,9,.geometry,5261984383,72021544⟩,
  ⟨274,275,9,.geometry,4864029333,62594861⟩,
  ⟨275,277,9,.geometry,4904069318,59431390⟩,
  ⟨277,278,9,.geometry,4928742147,56023468⟩,
  ⟨278,279,9,.geometry,4954304093,52904393⟩,
  ⟨279,281,9,.geometry,5517346821,55112114⟩,
  ⟨281,282,9,.geometry,4632558625,43526041⟩,
  ⟨282,283,8,.geometry,5507033216,48478354⟩,
  ⟨283,284,8,.geometry,5133902631,42718822⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 5821 2671 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 2671 5821 81431689158 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨284,286,8,.geometry,5265437285,41447345⟩,
  ⟨286,287,8,.geometry,5824059366,43126764⟩,
  ⟨287,288,8,.geometry,5009142305,34890772⟩,
  ⟨288,290,8,.geometry,5679842422,37324720⟩,
  ⟨290,291,8,.geometry,4518157966,27997248⟩,
  ⟨291,320,8,.geometry,6070798820,35411418⟩,
  ⟨320,322,8,.geometry,5085745791,27862283⟩,
  ⟨322,323,8,.geometry,5159568064,26643690⟩,
  ⟨323,325,8,.geometry,6165426950,29911411⟩,
  ⟨325,326,8,.geometry,6056453118,27491526⟩,
  ⟨326,327,8,.geometry,5744080508,24487855⟩,
  ⟨327,328,8,.geometry,5450190923,21820129⟩,
  ⟨328,330,8,.geometry,5586637410,20997125⟩,
  ⟨330,331,8,.geometry,5705903797,20076984⟩,
  ⟨331,332,8,.geometry,5621101566,18503354⟩,
  ⟨332,334,8,.geometry,6484730476,19999793⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 12694 5821 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 5821 12694 89885269184 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨334,335,8,.geometry,6108025161,17627430⟩,
  ⟨335,336,8,.geometry,6015610822,16225443⟩,
  ⟨336,337,8,.geometry,348456337,906657⟩,
  ⟨337,339,8,.off,2592610964,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 14384 12694 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 12694 14384 15099462814 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private theorem M19_63 (atoms : Atoms) : Ideal.Paid params 19 63 170505502951 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 35) (c := 63)
    (x := 90472901402) (y := 80032601549) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M127_569 (atoms : Atoms) : Ideal.Paid params 127 569 152182775538 [] :=
  Ideal.Paid.append (o := params) (a := 127) (b := 266) (c := 569)
    (x := 79161750958) (y := 73021024580) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M63_569 (atoms : Atoms) : Ideal.Paid params 63 569 225598533758 [] :=
  Ideal.Paid.append (o := params) (a := 63) (b := 127) (c := 569)
    (x := 73415758220) (y := 152182775538) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M127_569 atoms)

private theorem M19_569 (atoms : Atoms) : Ideal.Paid params 19 569 396104036709 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 63) (c := 569)
    (x := 170505502951) (y := 225598533758) (xs := []) (ys := [])
    (by decide) (by decide) (M19_63 atoms) (M63_569 atoms)

private theorem M569_2671 (atoms : Atoms) : Ideal.Paid params 569 2671 155026612292 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 1228) (c := 2671)
    (x := 78175953952) (y := 76850658340) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M5821_14384 (atoms : Atoms) : Ideal.Paid params 5821 14384 104984731998 [] :=
  Ideal.Paid.append (o := params) (a := 5821) (b := 12694) (c := 14384)
    (x := 89885269184) (y := 15099462814) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M2671_14384 (atoms : Atoms) : Ideal.Paid params 2671 14384 186416421156 [] :=
  Ideal.Paid.append (o := params) (a := 2671) (b := 5821) (c := 14384)
    (x := 81431689158) (y := 104984731998) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M5821_14384 atoms)

private theorem M569_14384 (atoms : Atoms) : Ideal.Paid params 569 14384 341443033448 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 2671) (c := 14384)
    (x := 155026612292) (y := 186416421156) (xs := []) (ys := [])
    (by decide) (by decide) (M569_2671 atoms) (M2671_14384 atoms)

private theorem M19_14384 (atoms : Atoms) : Ideal.Paid params 19 14384 737547070157 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 569) (c := 14384)
    (x := 396104036709) (y := 341443033448) (xs := []) (ys := [])
    (by decide) (by decide) (M19_569 atoms) (M569_14384 atoms)

private theorem budget : ticks 261972002541 ≤ params.sharpMainLo - ticks 737547070157 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 261972002541 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 737547070157) (amount := 261972002541)
    valid logRange (M19_14384 atoms) budget

end Ideal.G000
