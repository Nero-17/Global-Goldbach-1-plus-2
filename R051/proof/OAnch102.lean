import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G102 and Blocks.VerifiedGroups.V102. -/
namespace Ideal.G102

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨113140821289062,115969341821288,23,75606⟩
def heads : Array DesignQuote := #[
  ⟨1,4,40610498316924813809,13550493347266443795,6206061882327524177927978⟩,
  ⟨1,5,78677347424690759654,21463839199672700342,5764944738730714861359567⟩,
  ⟨1,6,134816208545212639478,32106844801167407181,5491147890980971147627451⟩,
  ⟨2,5,101264883108399472006,24273521547268629633,5658468186828036750463744⟩,
  ⟨2,6,184534864156791239852,38137436738689366173,5324778278633036599352727⟩,
  ⟨2,7,297609396732391155087,55955802006354689903,5056685531878079212990030⟩,
  ⟨3,7,427702394206519515030,69801193448120917416,5010894276669933418274415⟩,
  ⟨4,7,582779197233273317208,84190442179743529975,5001783559803260812059371⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22818855699,1063398230⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17949127567,689516484⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16758836980,611280364⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 4,13981677162,445371316⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74318063802 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,7,.progression 4,12593222452,371108563⟩,
  ⟨22,24,7,.progression 2,11998200454,341398192⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,6,.progression 3,10962310520,290339552⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 1,9706286804,233926139⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 1,8710215118,193688503⟩,
  ⟨35,66,6,.progression 1,8424805194,183011445⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 0,7665688847,155811536⟩,
  ⟨70,72,6,.progression 0,7230520288,140401549⟩,
  ⟨72,75,6,.progression 0,7033226067,133752157⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86367913380 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 0,6498162967,116591846⟩,
  ⟨79,80,6,.progression 0,6185930464,107231510⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 0,5767955629,95398836⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5294061623,82460235⟩,
  ⟨84,85,6,.progression 11,10074911237,151069666⟩,
  ⟨85,86,6,.progression 11,9519735458,136844765⟩,
  ⟨86,87,6,.progression 11,4550918382,63337547⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,7985235098,101832506⟩,
  ⟨90,91,6,.progression 11,3762158431,46276527⟩,
  ⟨91,92,6,.progression 11,3708056108,45223090⟩,
  ⟨92,93,6,.progression 11,6882614606,80618259⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 71256624790 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 11,3290628391,37701011⟩,
  ⟨94,95,6,.progression 11,3172208141,35742352⟩,
  ⟨95,96,6,.progression 11,6089380671,67439815⟩,
  ⟨96,97,6,.progression 10,5757477934,62030407⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,6,.progression 10,10653696989,109301030⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,6,.progression 10,2466515279,24208811⟩,
  ⟨129,130,5,.progression 10,6915294500,65572386⟩,
  ⟨130,131,5,.progression 10,6593202174,61192834⟩,
  ⟨131,132,5,.progression 10,2083830789,18931414⟩,
  ⟨132,133,5,.progression 10,4028047046,36156011⟩,
  ⟨133,134,5,.progression 10,5776730185,51123085⟩,
  ⟨134,135,5,.progression 10,3722714045,32637332⟩,
  ⟨135,136,5,.progression 10,1793417572,15584426⟩,
  ⟨136,137,5,.progression 10,6754166870,58072430⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 69773003930 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 10,1595174131,13627993⟩,
  ⟨138,139,5,.progression 10,4607634492,39280961⟩,
  ⟨139,140,5,.progression 9,4419408770,37089125⟩,
  ⟨140,141,5,.progression 9,4211038571,34730831⟩,
  ⟨141,142,5,.progression 9,4035136523,32839559⟩,
  ⟨142,143,5,.progression 9,3844704979,30896453⟩,
  ⟨143,144,5,.progression 9,4901721796,39024242⟩,
  ⟨144,145,5,.progression 9,5838408106,46137137⟩,
  ⟨145,146,5,.progression 9,3324253459,26139667⟩,
  ⟨146,147,5,.progression 9,3213008362,25231196⟩,
  ⟨147,148,5,.progression 9,3072567358,24136926⟩,
  ⟨148,149,5,.progression 9,2931679769,23100987⟩,
  ⟨149,150,5,.progression 9,4700004356,37204995⟩,
  ⟨150,151,5,.progression 9,5383513258,42957237⟩,
  ⟨151,152,5,.progression 9,4269792444,34461429⟩,
  ⟨152,153,5,.progression 9,4108507579,33524011⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 64976936702 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3140320064,26017477⟩,
  ⟨154,155,5,.progression 9,4498766392,37942379⟩,
  ⟨155,156,5,.progression 9,2890756393,24773149⟩,
  ⟨156,157,5,.progression 9,4812359858,42246520⟩,
  ⟨157,158,5,.progression 9,3302432366,29613247⟩,
  ⟨158,159,5,.progression 9,3817082538,34966482⟩,
  ⟨159,160,5,.progression 9,3648976083,34357856⟩,
  ⟨160,161,5,.progression 9,4077292660,39485638⟩,
  ⟨161,162,5,.progression 9,5020020701,50089639⟩,
  ⟨162,163,5,.progression 9,4271122521,43994535⟩,
  ⟨163,192,4,.progression 9,3079809666,32689456⟩,
  ⟨192,193,4,.progression 9,3923747109,43195671⟩,
  ⟨193,194,4,.progression 9,3762711754,42889881⟩,
  ⟨194,195,4,.progression 9,4085772160,48001181⟩,
  ⟨195,196,4,.progression 9,2591363357,31807362⟩,
  ⟨196,197,4,.progression 9,5776427300,73890148⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 63334921543 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,4,.progression 9,3555707792,47346486⟩,
  ⟨198,199,4,.progression 9,4930661649,68233909⟩,
  ⟨199,200,4,.progression 9,3622600985,52397171⟩,
  ⟨200,201,2,.progression 9,3485918472,52355145⟩,
  ⟨201,202,3,.progression 9,3667476765,57575199⟩,
  ⟨202,256,3,.progression 9,3513905147,57592817⟩,
  ⟨256,257,3,.progression 9,4587971037,78599903⟩,
  ⟨257,258,3,.progression 9,3232864851,57707363⟩,
  ⟨258,260,3,.progression 9,4205541569,78838262⟩,
  ⟨260,261,3,.progression 9,4563670633,89540747⟩,
  ⟨261,262,1,.progression 9,3343265883,68638995⟩,
  ⟨262,264,1,.progression 8,3442936594,73926126⟩,
  ⟨264,265,1,.progression 8,5426266054,121477041⟩,
  ⟨265,266,1,.progression 8,3382583609,79287488⟩,
  ⟨266,267,1,.progression 8,3889557961,95263654⟩,
  ⟨267,269,1,.geometry,3103676048,79306589⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 63112691944 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,1,.geometry,4178901108,101457102⟩,
  ⟨270,271,1,.geometry,4187948871,95860348⟩,
  ⟨271,273,1,.geometry,4028500996,87516172⟩,
  ⟨273,274,1,.geometry,4209078020,86208770⟩,
  ⟨274,275,1,.geometry,3871774068,74925079⟩,
  ⟨275,277,0,.geometry,3884572284,71138367⟩,
  ⟨277,278,0,.geometry,3869693929,67059049⟩,
  ⟨278,279,0,.geometry,3855478174,63325479⟩,
  ⟨279,281,0,.geometry,4252209164,65967961⟩,
  ⟨281,282,0,.geometry,3537951606,52099601⟩,
  ⟨282,283,0,.geometry,4168793076,58027278⟩,
  ⟨283,284,0,.geometry,3876182387,51133163⟩,
  ⟨284,286,0,.geometry,3964940223,49611128⟩,
  ⟨286,287,0,.geometry,4372374997,51621192⟩,
  ⟨287,288,0,.geometry,3748881714,41762876⟩,
  ⟨288,290,0,.geometry,4237884296,44676072⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 65307554550 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3360473202,33511374⟩,
  ⟨291,320,0,.geometry,4500209912,42385614⟩,
  ⟨320,322,0,.geometry,3756606037,33349544⟩,
  ⟨322,323,0,.geometry,3798049165,31890811⟩,
  ⟨323,325,11,.geometry,4513115815,35801874⟩,
  ⟨325,326,11,.geometry,4394130400,32905235⟩,
  ⟨326,327,11,.geometry,4131838053,29309882⟩,
  ⟨327,328,11,.geometry,3886064403,26116657⟩,
  ⟨328,330,11,.geometry,3947453474,25131403⟩,
  ⟨330,331,11,.geometry,3992989614,24029877⟩,
  ⟨331,332,11,.geometry,3894645635,22146203⟩,
  ⟨332,334,11,.geometry,4448617296,23937005⟩,
  ⟨334,335,11,.geometry,4147208943,21097367⟩,
  ⟨335,336,11,.geometry,4041059832,19419151⟩,
  ⟨336,340,11,.geometry,3936655551,17853207⟩,
  ⟨340,341,11,.geometry,4498667654,19280978⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 65685951168 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4324407215,17490403⟩,
  ⟨345,349,11,.geometry,3902345138,14873134⟩,
  ⟨349,352,11,.geometry,4245131859,15273623⟩,
  ⟨352,384,11,.geometry,4323591579,14676933⟩,
  ⟨384,389,11,.geometry,3975111601,12676560⟩,
  ⟨389,394,11,.geometry,4402087350,13252406⟩,
  ⟨394,398,11,.geometry,4489292531,12694414⟩,
  ⟨398,402,11,.geometry,4531554661,12055618⟩,
  ⟨402,407,11,.geometry,4486581778,11212135⟩,
  ⟨407,411,11,.geometry,4184904265,9847966⟩,
  ⟨411,418,11,.geometry,4512505692,9963922⟩,
  ⟨418,452,11,.geometry,4329131567,8988392⟩,
  ⟨452,458,11,.geometry,4829794073,9400166⟩,
  ⟨458,463,11,.geometry,4408107971,8041657⟩,
  ⟨463,470,10,.geometry,4544764624,7790469⟩,
  ⟨470,475,10,.geometry,5129977638,8289348⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 70805816688 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,10,.geometry,4640032196,7070652⟩,
  ⟨482,516,10,.geometry,4745005594,6811529⟩,
  ⟨516,522,10,.geometry,4651785023,6297790⟩,
  ⟨522,528,10,.geometry,4717228114,6018226⟩,
  ⟨528,533,10,.geometry,5223592059,6267555⟩,
  ⟨533,540,10,.geometry,4621692205,5217654⟩,
  ⟨540,546,10,.geometry,4764087152,5061478⟩,
  ⟨546,578,10,.geometry,2942104486,2973944⟩,
  ⟨578,581,10,.off,2083841876,0⟩,
  ⟨581,589,10,.off,5072000781,0⟩,
  ⟨589,596,10,.off,5004249425,0⟩,
  ⟨596,604,10,.off,5244362594,0⟩,
  ⟨604,611,10,.off,5212603526,0⟩,
  ⟨611,647,10,.off,5060331486,0⟩,
  ⟨647,654,10,.off,5214857821,0⟩,
  ⟨654,662,10,.off,5197263332,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 69975 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 69975 74440756498 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨662,674,10,.off,5592836651,0⟩,
  ⟨674,710,10,.off,3253098464,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 75606 69975 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 69975 75606 8845935115 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M39_152 (atoms : Atoms) : Ideal.Paid params 39 152 157624538170 [] :=
  Ideal.Paid.append (o := params) (a := 39) (b := 75) (c := 152)
    (x := 86367913380) (y := 71256624790) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M23_152 (atoms : Atoms) : Ideal.Paid params 23 152 231942601972 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 152)
    (x := 74318063802) (y := 157624538170) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M39_152 atoms)

private theorem M321_1491 (atoms : Atoms) : Ideal.Paid params 321 1491 128311858245 [] :=
  Ideal.Paid.append (o := params) (a := 321) (b := 689) (c := 1491)
    (x := 64976936702) (y := 63334921543) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M152_1491 (atoms : Atoms) : Ideal.Paid params 152 1491 198084862175 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 1491)
    (x := 69773003930) (y := 128311858245) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M321_1491 atoms)

private theorem M23_1491 (atoms : Atoms) : Ideal.Paid params 23 1491 430027464147 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 152) (c := 1491)
    (x := 231942601972) (y := 198084862175) (xs := []) (ys := [])
    (by decide) (by decide) (M23_152 atoms) (M152_1491 atoms)

private theorem M3245_15427 (atoms : Atoms) : Ideal.Paid params 3245 15427 130993505718 [] :=
  Ideal.Paid.append (o := params) (a := 3245) (b := 7073) (c := 15427)
    (x := 65307554550) (y := 65685951168) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1491_15427 (atoms : Atoms) : Ideal.Paid params 1491 15427 194106197662 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 15427)
    (x := 63112691944) (y := 130993505718) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M3245_15427 atoms)

private theorem M33664_75606 (atoms : Atoms) : Ideal.Paid params 33664 75606 83286691613 [] :=
  Ideal.Paid.append (o := params) (a := 33664) (b := 69975) (c := 75606)
    (x := 74440756498) (y := 8845935115) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M15427_75606 (atoms : Atoms) : Ideal.Paid params 15427 75606 154092508301 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 75606)
    (x := 70805816688) (y := 83286691613) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M33664_75606 atoms)

private theorem M1491_75606 (atoms : Atoms) : Ideal.Paid params 1491 75606 348198705963 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 15427) (c := 75606)
    (x := 194106197662) (y := 154092508301) (xs := []) (ys := [])
    (by decide) (by decide) (M1491_15427 atoms) (M15427_75606 atoms)

private theorem M23_75606 (atoms : Atoms) : Ideal.Paid params 23 75606 778226170110 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 1491) (c := 75606)
    (x := 430027464147) (y := 348198705963) (xs := []) (ys := [])
    (by decide) (by decide) (M23_1491 atoms) (M1491_75606 atoms)

private theorem budget : ticks 221613902807 ≤ params.sharpMainLo - ticks 778226170110 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 221613902807 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 778226170110) (amount := 221613902807)
    valid logRange (M23_75606 atoms) budget

end Ideal.G102
