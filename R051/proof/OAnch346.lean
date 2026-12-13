import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G346 and Blocks.VerifiedGroups.V346. -/
namespace Ideal.G346

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3555644542523458,3598312277033739,29,309596⟩
def heads : Array DesignQuote := #[
  ⟨1,4,7589097146540791562,2532263963436682098,6501587540091169516970574⟩,
  ⟨1,5,14702852549434030121,4011079532635269411,6039464896310179526793744⟩,
  ⟨2,5,18923915397495416580,4536142139227127379,5927918051259595736061406⟩,
  ⟨2,6,34485028480727966010,7126977168747236670,5578338206502855463319881⟩,
  ⟨2,7,55615873241757052399,10456804585234842263,5297479185929064133083101⟩,
  ⟨2,8,83247032473175388065,14587367582143460250,5089415346703218718226840⟩,
  ⟨3,8,125598380881208325983,19022127523597984443,5021796107975991179499621⟩,
  ⟨4,8,185860105250758149530,24535838756321556245,5005687306962530925629657⟩,
  ⟨5,8,252160491459979341401,29877474667024829369,5000933890270034457274586⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17895395551,643589500⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16704913574,565384524⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13927187908,400801384⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12538369506,329354613⟩,
  ⟨22,24,8,.progression 5,11943172273,300974020⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10908065342,254839100⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86412047295 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9654031253,204463815⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8658913810,168822503⟩,
  ⟨35,66,7,.progression 4,8373637304,158947011⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7614864839,134169068⟩,
  ⟨70,72,7,.progression 4,7179877553,121002041⟩,
  ⟨72,75,7,.progression 4,6982653664,115319757⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6447773938,100209410⟩,
  ⟨79,80,7,.progression 3,6135632979,91744807⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5717759414,81036471⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67940859637 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 2,5243954809,69680700⟩,
  ⟨84,85,7,.progression 2,9974760940,127317206⟩,
  ⟨85,86,7,.progression 2,9419632157,114942575⟩,
  ⟨86,87,7,.progression 1,4500872609,53011481⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7885067415,83939456⟩,
  ⟨90,91,7,.progression 1,3712036303,37838843⟩,
  ⟨91,92,7,.progression 1,3657918382,36900103⟩,
  ⟨92,93,7,.progression 0,6782195270,64796552⟩,
  ⟨93,94,7,.progression 0,3240363788,29874143⟩,
  ⟨94,95,7,.progression 0,3121892207,27975192⟩,
  ⟨95,96,7,.progression 0,5988622927,52021917⟩,
  ⟨96,97,7,.progression 0,5656538205,47144213⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 0,10448780675,82523363⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80460601431 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2414445062,18100737⟩,
  ⟨129,130,6,.progression 12,6757405006,48029859⟩,
  ⟨130,131,6,.progression 12,6436989545,44126673⟩,
  ⟨131,132,6,.progression 12,2032342758,13399153⟩,
  ⟨132,133,6,.progression 12,3925771354,25269900⟩,
  ⟨133,134,6,.progression 12,5624630334,35113331⟩,
  ⟨134,135,6,.progression 12,3621939221,22109518⟩,
  ⟨135,136,6,.progression 12,1743355938,10392868⟩,
  ⟨136,137,6,.progression 12,6555888277,37711853⟩,
  ⟨137,138,6,.progression 12,1546030006,8618798⟩,
  ⟨138,139,6,.progression 12,4460989509,24392565⟩,
  ⟨139,140,6,.progression 12,4273577594,22909376⟩,
  ⟨140,141,6,.progression 12,4066083640,21346920⟩,
  ⟨141,142,6,.progression 11,3890897341,20071773⟩,
  ⟨142,143,6,.progression 11,3701215227,18495354⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61421649490 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4711251721,22893082⟩,
  ⟨144,145,6,.progression 11,5601368571,26456424⟩,
  ⟨145,146,6,.progression 11,3182647765,14607548⟩,
  ⟨146,147,6,.progression 11,3071766055,13858219⟩,
  ⟨147,148,6,.progression 11,2931764646,12951798⟩,
  ⟨148,149,6,.progression 11,2791290997,12088660⟩,
  ⟨149,150,6,.progression 11,4466534531,19060928⟩,
  ⟨150,151,6,.progression 11,5104005593,21448054⟩,
  ⟨151,152,6,.progression 11,4037372791,16736124⟩,
  ⟨152,153,6,.progression 11,3876425487,15931273⟩,
  ⟨153,154,6,.progression 11,2954928294,12050104⟩,
  ⟨154,155,6,.progression 11,4221019593,17124782⟩,
  ⟨155,156,6,.progression 11,2705739060,10953596⟩,
  ⟨156,157,6,.progression 10,4488848194,17815874⟩,
  ⟨157,158,6,.progression 10,3071457852,12011898⟩,
  ⟨158,159,6,.progression 10,3539986999,13677702⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61016074215 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3371651713,12870881⟩,
  ⟨160,161,5,.progression 10,3751136586,14198501⟩,
  ⟨161,162,5,.progression 10,4597360897,17298042⟩,
  ⟨162,163,5,.progression 10,3892488278,14597392⟩,
  ⟨163,192,5,.progression 10,2795546612,10477188⟩,
  ⟨192,193,5,.progression 10,3551917676,13337945⟩,
  ⟨193,194,5,.progression 10,3397179768,12811321⟩,
  ⟨194,195,5,.progression 10,3680275277,13954062⟩,
  ⟨195,196,5,.progression 10,2326148272,8913963⟩,
  ⟨196,197,5,.progression 10,5167938102,20056166⟩,
  ⟨197,198,5,.progression 10,3170528965,12485544⟩,
  ⟨198,199,5,.progression 10,4382031499,17535309⟩,
  ⟨199,200,5,.progression 10,3206936016,13100698⟩,
  ⟨200,201,5,.progression 10,3075814550,12810057⟩,
  ⟨201,202,5,.progression 10,3230079977,13772633⟩,
  ⟨202,256,5,.progression 10,3091574823,13504319⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56910333032 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4032027787,18083280⟩,
  ⟨257,258,5,.progression 10,2838056566,13061507⟩,
  ⟨258,260,5,.progression 10,3686996645,17527020⟩,
  ⟨260,261,5,.progression 10,3995756583,19603823⟩,
  ⟨261,262,5,.progression 10,2925130366,14821199⟩,
  ⟨262,264,5,.progression 10,3010786465,15796179⟩,
  ⟨264,265,5,.progression 10,4742784835,25732913⟩,
  ⟨265,266,5,.progression 10,2954812921,16649808⟩,
  ⟨266,267,5,.progression 10,3395717203,19852875⟩,
  ⟨267,269,5,.progression 10,2707942060,16454312⟩,
  ⟨269,270,5,.progression 10,3643940079,22942902⟩,
  ⟨270,271,4,.progression 10,3645356478,23946451⟩,
  ⟨271,273,4,.progression 10,3497907720,23886378⟩,
  ⟨273,274,4,.progression 10,3644165882,26004675⟩,
  ⟨274,275,4,.progression 10,3342486698,24889789⟩,
  ⟨275,277,4,.progression 10,3343900538,25955634⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 55732977571 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3332229909,27034661⟩,
  ⟨278,279,4,.progression 10,3321118650,28127853⟩,
  ⟨279,281,4,.progression 10,3664226390,32485582⟩,
  ⟨281,282,4,.progression 10,3049796798,28189374⟩,
  ⟨282,283,4,.progression 10,3594983139,34754451⟩,
  ⟨283,284,3,.progression 10,3342463708,33734561⟩,
  ⟨284,286,3,.progression 9,3412330757,35975955⟩,
  ⟨286,287,3,.progression 9,3754615583,41419824⟩,
  ⟨287,288,3,.progression 9,3211795208,37073864⟩,
  ⟨288,290,3,.progression 9,3622510091,43651697⟩,
  ⟨290,291,3,.progression 9,2865728887,36056272⟩,
  ⟨291,320,3,.geometry,3828055083,49113702⟩,
  ⟨320,322,3,.geometry,3186953623,38643286⟩,
  ⟨322,323,3,.geometry,3213727429,36952997⟩,
  ⟨323,325,3,.geometry,3815191373,41484877⟩,
  ⟨325,326,2,.geometry,3713257756,38128435⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 55511811775 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3487241719,33962371⟩,
  ⟨327,328,2,.geometry,3275558964,30262266⟩,
  ⟨328,330,2,.geometry,3322817325,29120613⟩,
  ⟨330,331,2,.geometry,3356255505,27844231⟩,
  ⟨331,332,2,.geometry,3268612594,25661549⟩,
  ⟨332,334,1,.geometry,3726671139,27736604⟩,
  ⟨334,335,1,.geometry,3465492644,24446214⟩,
  ⟨335,336,1,.geometry,3367929509,22501604⟩,
  ⟨336,340,1,.geometry,3271865910,20687087⟩,
  ⟨340,341,1,.geometry,3728573755,22341484⟩,
  ⟨341,345,1,.geometry,3573599579,20266679⟩,
  ⟨345,349,1,.geometry,3214790157,17233960⟩,
  ⟨349,352,1,.geometry,3486315630,17698010⟩,
  ⟨352,384,1,.geometry,3539298050,17006598⟩,
  ⟨384,389,1,.geometry,3242433619,14688697⟩,
  ⟨389,394,1,.geometry,3578592208,15355938⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 55272862212 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3635456268,14709366⟩,
  ⟨398,402,0,.geometry,3643459014,13969165⟩,
  ⟨402,407,0,.geometry,3580156543,12991787⟩,
  ⟨407,411,0,.geometry,3314656516,11411079⟩,
  ⟨411,418,0,.geometry,3545375243,11545427⟩,
  ⟨418,452,0,.geometry,3374212728,10415046⟩,
  ⟨452,458,0,.geometry,3732238786,10892164⟩,
  ⟨458,463,0,.geometry,3376557011,9318018⟩,
  ⟨463,470,0,.geometry,3457683037,9026948⟩,
  ⟨470,475,0,.geometry,3895428689,9604991⟩,
  ⟨475,482,0,.geometry,3516470322,8192854⟩,
  ⟨482,516,0,.geometry,3588617836,7892589⟩,
  ⟨516,522,0,.geometry,3510802071,7297297⟩,
  ⟨522,528,0,.geometry,3552485637,6973347⟩,
  ⟨528,533,0,.geometry,3924783765,7262225⟩,
  ⟨533,540,12,.geometry,3457666434,6045685⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 57263597888 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3539847219,5864704⟩,
  ⟨546,581,12,.geometry,3708516386,5816625⟩,
  ⟨581,589,12,.geometry,3714085832,5513870⟩,
  ⟨589,596,12,.geometry,3636423154,5107162⟩,
  ⟨596,604,12,.geometry,3780855358,5022400⟩,
  ⟨604,611,12,.geometry,3727992917,4687502⟩,
  ⟨611,647,12,.geometry,3588404374,4261873⟩,
  ⟨647,654,12,.geometry,3666425968,4117003⟩,
  ⟨654,662,12,.geometry,3622160001,3845184⟩,
  ⟨662,674,12,.geometry,3862265477,3870798⟩,
  ⟨674,716,12,.geometry,3733393422,3530949⟩,
  ⟨716,728,12,.geometry,3842573211,3428091⟩,
  ⟨728,769,12,.geometry,3792116584,3192414⟩,
  ⟨769,782,12,.geometry,3759619201,2982592⟩,
  ⟨782,795,12,.geometry,3944040076,2948995⟩,
  ⟨795,837,12,.geometry,3846228376,2710326⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 59831848044 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3888051121,2579660⟩,
  ⟨852,866,12,.geometry,3922580022,2448369⟩,
  ⟨866,910,12,.geometry,3935181625,2310378⟩,
  ⟨910,924,12,.geometry,3952188470,2181642⟩,
  ⟨924,968,12,.geometry,4116117054,2135770⟩,
  ⟨968,981,12,.geometry,4073626895,1984590⟩,
  ⟨981,1024,12,.geometry,4171798988,1907342⟩,
  ⟨1024,1037,12,.geometry,4077410402,1750123⟩,
  ⟨1037,1051,12,.geometry,4329722509,1741640⟩,
  ⟨1051,1052,12,.geometry,264639433,102776⟩,
  ⟨1052,1097,11,.off,3925584104,0⟩,
  ⟨1097,1155,11,.off,4183905004,0⟩,
  ⟨1155,1182,11,.off,4349459741,0⟩,
  ⟨1182,1238,11,.off,4333772442,0⟩,
  ⟨1238,1291,11,.off,4390393456,0⟩,
  ⟨1291,1345,11,.off,4343482848,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 62277056404 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4508396542,0⟩,
  ⟨1372,1377,11,.off,4441443297,0⟩,
  ⟨1377,1410,11,.off,4448558262,0⟩,
  ⟨1410,1415,11,.off,4595192227,0⟩,
  ⟨1415,1420,11,.off,4520381379,0⟩,
  ⟨1420,1425,11,.off,4685647327,0⟩,
  ⟨1425,1429,11,.off,4623552486,0⟩,
  ⟨1429,1433,11,.off,4661553572,0⟩,
  ⟨1433,1435,11,.off,2375176054,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 309596 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 309596 38859901146 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148401461068 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67940859637) (y := 80460601431) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234813508363 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86412047295) (y := 148401461068) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117926407247 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61016074215) (y := 56910333032) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 179348056737 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61421649490) (y := 117926407247) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 414161565100 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234813508363) (y := 179348056737) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 110784673987 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 55511811775) (y := 55272862212) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 166517651558 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 55732977571) (y := 110784673987) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 117095445932 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 57263597888) (y := 59831848044) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_309596 (atoms : Atoms) : Ideal.Paid params 98458 309596 101136957550 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 309596)
    (x := 62277056404) (y := 38859901146) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_309596 (atoms : Atoms) : Ideal.Paid params 20670 309596 218232403482 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 309596)
    (x := 117095445932) (y := 101136957550) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_309596 atoms)

private theorem M1996_309596 (atoms : Atoms) : Ideal.Paid params 1996 309596 384750055040 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 309596)
    (x := 166517651558) (y := 218232403482) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_309596 atoms)

private theorem M29_309596 (atoms : Atoms) : Ideal.Paid params 29 309596 798911620140 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 309596)
    (x := 414161565100) (y := 384750055040) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_309596 atoms)

private theorem budget : ticks 201023964569 ≤ params.sharpMainLo - ticks 798911620140 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 201023964569 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 798911620140) (amount := 201023964569)
    valid logRange (M29_309596 atoms) budget

end Ideal.G346
