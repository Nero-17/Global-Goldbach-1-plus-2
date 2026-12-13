import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G363 and Blocks.VerifiedGroups.V363. -/
namespace Ideal.G363

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4142117587762937,4162828175701751,29,343506⟩
def heads : Array DesignQuote := #[
  ⟨1,4,7031338901690826413,2346156232704538126,6501587522562423181254287⟩,
  ⟨1,5,13622271200640984493,3716286841042490181,6039464880027348984547487⟩,
  ⟨2,5,17533108578191079182,4202760180632145068,5927918035277503488790673⟩,
  ⟨2,6,31950562905436432471,6603182822262427924,5578338191463255551195659⟩,
  ⟨2,7,51528403255895619191,9688285899913277270,5297479171646680285093682⟩,
  ⟨2,8,77128819504430209635,13515274815643747029,5089415332981789904209625⟩,
  ⟨3,8,116367570769898731018,17624103842721637195,5021796094436868683094056⟩,
  ⟨4,8,172200381647443615251,22732587065944226224,5005687293466838912163266⟩,
  ⟨5,8,233628045384359098599,27681641574355955493,5000933876787157996150902⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17892829263,641741718⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16702331373,563517285⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13924563754,399426068⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12535721109,327956421⟩,
  ⟨22,24,8,.progression 5,11940512704,299565269⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10905384969,253410659⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86386960592 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9651322899,203008836⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8656755677,167366408⟩,
  ⟨35,66,7,.progression 5,8371542168,157902825⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7612751950,133118867⟩,
  ⟨70,72,7,.progression 4,7177753856,119942768⟩,
  ⟨72,75,7,.progression 4,6980524593,114256067⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6445630001,99501122⟩,
  ⟨79,80,7,.progression 3,6133479749,91031229⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5715592895,80315377⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67911797287 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5241772210,69110978⟩,
  ⟨84,85,7,.progression 2,9970376992,126425251⟩,
  ⟨85,86,7,.progression 2,9415227066,114042902⟩,
  ⟨86,87,7,.progression 2,4498661635,52592730⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7880596135,83152472⟩,
  ⟨90,91,7,.progression 1,3709789581,37441763⟩,
  ⟨91,92,7,.progression 1,3655668794,36502127⟩,
  ⟨92,93,7,.progression 1,6777668234,64230198⟩,
  ⟨93,94,7,.progression 0,3238091831,29630762⟩,
  ⟨94,95,7,.progression 0,3119613292,27730396⟩,
  ⟨95,96,7,.progression 0,5984049501,51529151⟩,
  ⟨96,97,7,.progression 0,5651943757,46647145⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10441979873,81517165⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80405991941 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 0,2412777190,17889249⟩,
  ⟨129,130,6,.progression 12,6752371639,47604321⟩,
  ⟨130,131,6,.progression 12,6431935313,43697883⟩,
  ⟨131,132,6,.progression 12,2030650248,13255011⟩,
  ⟨132,133,6,.progression 12,3922376276,24980055⟩,
  ⟨133,134,6,.progression 12,5619517938,34675479⟩,
  ⟨134,135,6,.progression 12,3618520969,21816064⟩,
  ⟨135,136,6,.progression 12,1741641343,10245289⟩,
  ⟨136,137,6,.progression 12,6548994459,37115997⟩,
  ⟨137,138,6,.progression 12,1544298186,8468526⟩,
  ⟨138,139,6,.progression 12,4455777221,23939126⟩,
  ⟨139,140,6,.progression 12,4268346758,22453042⟩,
  ⟨140,141,6,.progression 12,4060831329,20887229⟩,
  ⟨141,142,6,.progression 12,3885625984,19629672⟩,
  ⟨142,143,6,.progression 11,3695922278,18234977⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61354479051 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4704167690,22543403⟩,
  ⟨144,145,6,.progression 11,5592477416,26015935⟩,
  ⟨145,146,6,.progression 11,3177289525,14341043⟩,
  ⟨146,147,6,.progression 11,3066392355,13590267⟩,
  ⟨147,148,6,.progression 11,2926370696,12681944⟩,
  ⟨148,149,6,.progression 11,2785875697,11816801⟩,
  ⟨149,150,6,.progression 11,4457479473,18605057⟩,
  ⟨150,151,6,.progression 11,5093096927,20897006⟩,
  ⟨151,152,6,.progression 11,4028244361,16273357⟩,
  ⟨152,153,6,.progression 11,3867267403,15465722⟩,
  ⟨153,154,6,.progression 11,2947573642,11675014⟩,
  ⟨154,155,6,.progression 11,4209944778,16558121⟩,
  ⟨155,156,6,.progression 11,2698332865,10573663⟩,
  ⟨156,157,6,.progression 10,4475832584,17393948⟩,
  ⟨157,158,6,.progression 10,3062129392,11708543⟩,
  ⟨158,159,6,.progression 10,3528757183,13311440⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60874683251 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3360642018,12501919⟩,
  ⟨160,161,6,.progression 10,3740828125,13765006⟩,
  ⟨161,162,5,.progression 10,4585162233,16736745⟩,
  ⟨162,163,5,.progression 10,3881601357,14094890⟩,
  ⟨163,192,5,.progression 10,2787352190,10097921⟩,
  ⟨192,193,5,.progression 10,3540948331,12828701⟩,
  ⟨193,194,5,.progression 10,3386170188,12298786⟩,
  ⟨194,195,5,.progression 10,3667851091,13374319⟩,
  ⟨195,196,5,.progression 10,2317829204,8524498⟩,
  ⟨196,197,5,.progression 10,5148448870,19141024⟩,
  ⟨197,198,5,.progression 10,3157952209,11893313⟩,
  ⟨198,199,5,.progression 10,4363799468,16674494⟩,
  ⟨199,200,5,.progression 10,3192854226,12433854⟩,
  ⟨200,201,5,.progression 10,3061684682,12139278⟩,
  ⟨201,202,5,.progression 10,3214478219,13029953⟩,
  ⟨202,256,5,.progression 10,3075917173,12757063⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56695811348 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4010598691,17057928⟩,
  ⟨257,258,5,.progression 10,2822289233,12305271⟩,
  ⟨258,260,5,.progression 10,3665410503,16488808⟩,
  ⟨260,261,5,.progression 10,3971202677,18419843⟩,
  ⟨261,262,5,.progression 10,2906286720,13910306⟩,
  ⟨262,264,5,.progression 10,2990417985,14809047⟩,
  ⟨264,265,5,.progression 10,4709206826,24101735⟩,
  ⟨265,266,5,.progression 10,2932831767,15579242⟩,
  ⟨266,267,5,.progression 10,3369245744,18560490⟩,
  ⟨267,269,5,.progression 10,2685802267,15370750⟩,
  ⟨269,270,5,.progression 10,3612842632,21417582⟩,
  ⟨270,271,5,.progression 10,3616574681,22338500⟩,
  ⟨271,273,4,.progression 10,3475045989,22269610⟩,
  ⟨273,274,4,.progression 10,3619131511,24230149⟩,
  ⟨274,275,4,.progression 10,3318408892,23179310⟩,
  ⟨275,277,4,.progression 10,3318688650,24160817⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 55328184156 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3305871414,25154072⟩,
  ⟨278,279,4,.progression 10,3293609239,26161000⟩,
  ⟨279,281,4,.progression 10,3632366776,30202648⟩,
  ⟨281,282,4,.progression 10,3022092151,26200202⟩,
  ⟨282,283,4,.progression 10,3560762121,32292177⟩,
  ⟨283,284,4,.progression 10,3310642577,31336314⟩,
  ⟨284,286,4,.progression 10,3386243596,33423724⟩,
  ⟨286,287,3,.progression 9,3727586086,38539356⟩,
  ⟨287,288,3,.progression 9,3187521156,34481544⟩,
  ⟨288,290,3,.progression 9,3593852650,40585177⟩,
  ⟨290,291,3,.progression 9,2842004144,33512577⟩,
  ⟨291,320,3,.progression 9,3794866992,46775781⟩,
  ⟨320,322,3,.geometry,3157989552,38800505⟩,
  ⟨322,323,3,.geometry,3183212187,37103339⟩,
  ⟨323,325,3,.geometry,3777277164,41653657⟩,
  ⟨325,326,3,.geometry,3682240179,38283559⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 55012643616 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3464092749,34100546⟩,
  ⟨327,328,2,.geometry,3252773541,30385387⟩,
  ⟨328,330,2,.geometry,3298605450,29239090⟩,
  ⟨330,331,2,.geometry,3330604500,27957514⟩,
  ⟨331,332,2,.geometry,3242415770,25765952⟩,
  ⟨332,334,2,.geometry,3696525262,27849450⟩,
  ⟨334,335,2,.geometry,3439135651,24545673⟩,
  ⟨335,336,1,.geometry,3341494596,22593151⟩,
  ⟨336,340,1,.geometry,3244941835,20771252⟩,
  ⟨340,341,1,.geometry,3696461321,22432379⟩,
  ⟨341,345,1,.geometry,3541369275,20349133⟩,
  ⟨345,349,1,.geometry,3184412492,17304075⟩,
  ⟨349,352,1,.geometry,3451870244,17770013⟩,
  ⟨352,384,1,.geometry,3502743172,17075789⟩,
  ⟨384,389,1,.geometry,3207335623,14748458⟩,
  ⟨389,394,1,.geometry,3538170235,15418413⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54801257991 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3592761428,14769211⟩,
  ⟨398,402,1,.geometry,3611018701,14025997⟩,
  ⟨402,407,0,.geometry,3552213159,13044643⟩,
  ⟨407,411,0,.geometry,3287587606,11457505⟩,
  ⟨411,418,0,.geometry,3515021770,11592399⟩,
  ⟨418,452,0,.geometry,3343995346,10457419⟩,
  ⟨452,458,0,.geometry,3697223014,10936478⟩,
  ⟨458,463,0,.geometry,3343391587,9355928⟩,
  ⟨463,470,0,.geometry,3422161319,9063674⟩,
  ⟨470,475,0,.geometry,3853541986,9644068⟩,
  ⟨475,482,0,.geometry,3476933264,8226186⟩,
  ⟨482,516,0,.geometry,3546424084,7924699⟩,
  ⟨516,522,0,.geometry,3467701873,7326985⟩,
  ⟨522,528,0,.geometry,3506954997,7001717⟩,
  ⟨528,533,0,.geometry,3872232460,7291770⟩,
  ⟨533,540,0,.geometry,3416010103,6070281⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56663361657 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3510721970,5888564⟩,
  ⟨546,581,12,.geometry,3677100399,5840289⟩,
  ⟨581,589,12,.geometry,3681130366,5536302⟩,
  ⟨589,596,12,.geometry,3602629855,5127939⟩,
  ⟨596,604,12,.geometry,3744072224,5042833⟩,
  ⟨604,611,12,.geometry,3690068785,4706572⟩,
  ⟨611,647,12,.geometry,3550192437,4279211⟩,
  ⟨647,654,12,.geometry,3625612730,4133751⟩,
  ⟨654,662,12,.geometry,3580035488,3860827⟩,
  ⟨662,674,12,.geometry,3815319251,3886545⟩,
  ⟨674,716,12,.geometry,3685980938,3545313⟩,
  ⟨716,728,12,.geometry,3791607851,3442037⟩,
  ⟨728,769,12,.geometry,3739639898,3205400⟩,
  ⟨769,782,12,.geometry,3705322537,2994724⟩,
  ⟨782,795,12,.geometry,3884646960,2960991⟩,
  ⟨795,837,12,.geometry,3785877346,2721351⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 59137131684 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3824491792,2590153⟩,
  ⟨852,866,12,.geometry,3855789448,2458328⟩,
  ⟨866,910,12,.geometry,3865440897,2319776⟩,
  ⟨910,924,12,.geometry,3879327402,2190516⟩,
  ⟨924,968,12,.geometry,4037234156,2144456⟩,
  ⟨968,981,12,.geometry,3992484540,1992662⟩,
  ⟨981,1024,12,.geometry,4085480725,1915099⟩,
  ⟨1024,1037,12,.geometry,3989872385,1757240⟩,
  ⟨1037,1051,12,.geometry,4233260198,1748723⟩,
  ⟨1051,1097,12,.geometry,4100764258,1589146⟩,
  ⟨1097,1099,12,.geometry,288634947,107956⟩,
  ⟨1099,1155,12,.off,3831336146,0⟩,
  ⟨1155,1182,11,.off,4288224438,0⟩,
  ⟨1182,1238,11,.off,4270131158,0⟩,
  ⟨1238,1291,11,.off,4323194305,0⟩,
  ⟨1291,1345,11,.off,4274191788,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 61160672638 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4433474627,0⟩,
  ⟨1372,1377,11,.off,4364564153,0⟩,
  ⟨1377,1410,11,.off,4368473663,0⟩,
  ⟨1410,1415,11,.off,4509110835,0⟩,
  ⟨1415,1420,11,.off,4432382067,0⟩,
  ⟨1420,1425,11,.off,4590868640,0⟩,
  ⟨1425,1429,11,.off,4526453844,0⟩,
  ⟨1429,1433,11,.off,4559949349,0⟩,
  ⟨1433,1439,11,.off,4757336180,0⟩,
  ⟨1439,1443,11,.off,4822130667,0⟩,
  ⟨1443,1474,11,.off,2914752151,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 343506 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 343506 48279496176 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148317789228 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67911797287) (y := 80405991941) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234704749820 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86386960592) (y := 148317789228) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117570494599 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60874683251) (y := 56695811348) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178924973650 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61354479051) (y := 117570494599) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413629723470 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234704749820) (y := 178924973650) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 109813901607 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 55012643616) (y := 54801257991) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 165142085763 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 55328184156) (y := 109813901607) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 115800493341 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56663361657) (y := 59137131684) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_343506 (atoms : Atoms) : Ideal.Paid params 98458 343506 109440168814 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 343506)
    (x := 61160672638) (y := 48279496176) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_343506 (atoms : Atoms) : Ideal.Paid params 20670 343506 225240662155 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 343506)
    (x := 115800493341) (y := 109440168814) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_343506 atoms)

private theorem M1996_343506 (atoms : Atoms) : Ideal.Paid params 1996 343506 390382747918 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 343506)
    (x := 165142085763) (y := 225240662155) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_343506 atoms)

private theorem M29_343506 (atoms : Atoms) : Ideal.Paid params 29 343506 804012471388 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 343506)
    (x := 413629723470) (y := 390382747918) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_343506 atoms)

private theorem budget : ticks 195927845226 ≤ params.sharpMainLo - ticks 804012471388 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 195927845226 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 804012471388) (amount := 195927845226)
    valid logRange (M29_343506 atoms) budget

end Ideal.G363
