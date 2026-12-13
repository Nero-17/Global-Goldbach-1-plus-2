import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G216 and Blocks.VerifiedGroups.V216. -/
namespace Ideal.G216

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨805312083208357,815781140290065,29,170509⟩
def heads : Array DesignQuote := #[
  ⟨1,4,15946584844510808024,5320911477060281618,6501587802742771048809302⟩,
  ⟨1,5,30894356448690981199,8428267917075800411,6039465140292917224261582⟩,
  ⟨1,6,52938491047285844696,12607487758310155461,5752630384289559677990583⟩,
  ⟨2,5,39763855711107309293,9531554023867827308,5927918290736055956267305⟩,
  ⟨2,6,72461625746107111091,14975537764423105597,5578338431856963946749525⟩,
  ⟨2,7,116862791161055186231,21972326872053554654,5297479399937009682692506⟩,
  ⟨2,8,174922739550522352050,30651659032648484315,5089415552305786311060323⟩,
  ⟨3,8,263913428783481078814,39970184040786953533,5021796310846871897926887⟩,
  ⟨4,8,390538251090674633226,51555851966013354125,5005687509182647140948547⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17933249582,664541611⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16741792929,585441882⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13961840624,421409208⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 6,12571941140,350305213⟩,
  ⟨22,24,8,.progression 5,11976288316,321345843⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10940402616,273449526⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86742008490 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9685452422,221182856⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 4,8690209917,182367962⟩,
  ⟨35,66,8,.progression 4,8405030951,171996366⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 4,7646524476,145980981⟩,
  ⟨70,72,8,.progression 3,7211699153,131318537⟩,
  ⟨72,75,8,.progression 3,7014555781,124947547⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,8,.progression 1,6479898820,108467371⟩,
  ⟨79,80,8,.progression 1,6167897098,99310245⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,8,.progression 1,5750222648,87726934⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68324790065 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5275529880,75618755⟩,
  ⟨84,85,7,.progression 1,10036419378,139044528⟩,
  ⟨85,86,7,.progression 0,9479684161,125748958⟩,
  ⟨86,87,7,.progression 0,4530297978,58023717⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 0,7940744636,92328161⟩,
  ⟨90,91,7,.progression 0,3739227518,41729322⟩,
  ⟨91,92,7,.progression 0,3684959839,40721798⟩,
  ⟨92,93,7,.progression 12,6834798102,71801342⟩,
  ⟨93,94,7,.progression 12,3266251987,33119928⟩,
  ⟨94,95,7,.progression 12,3147458400,31028152⟩,
  ⟨95,96,7,.progression 12,6039066981,57729397⟩,
  ⟨96,97,7,.progression 12,5706092583,52357651⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 12,10548067600,91761768⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81139612520 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 12,2439436546,20202945⟩,
  ⟨129,130,7,.progression 12,6832825269,54406149⟩,
  ⟨130,131,7,.progression 12,6512722439,50551685⟩,
  ⟨131,132,7,.progression 12,2057703433,15558979⟩,
  ⟨132,133,7,.progression 12,3976643400,29612963⟩,
  ⟨133,134,7,.progression 12,5701234763,41674117⟩,
  ⟨134,135,7,.progression 11,3673158497,26407107⟩,
  ⟨135,136,7,.progression 11,1769047526,12409988⟩,
  ⟨136,137,7,.progression 11,6659185650,45012991⟩,
  ⟨137,138,7,.progression 11,1571979688,10283330⟩,
  ⟨138,139,7,.progression 11,4539090728,29095565⟩,
  ⟨139,140,7,.progression 11,4351956728,27318131⟩,
  ⟨140,141,7,.progression 11,4144784568,25445957⟩,
  ⟨141,142,7,.progression 11,3969883653,23942917⟩,
  ⟨142,143,7,.progression 11,3780525077,22396850⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62414497639 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,7,.progression 11,4817399248,28132691⟩,
  ⟨144,145,7,.progression 11,5734594144,33056726⟩,
  ⟨145,146,6,.progression 11,3260854963,18600866⟩,
  ⟨146,147,6,.progression 11,3148605984,17873239⟩,
  ⟨147,148,6,.progression 11,3006884176,16995304⟩,
  ⟨148,149,6,.progression 10,2864692711,16064454⟩,
  ⟨149,150,6,.progression 10,4586611831,25327519⟩,
  ⟨150,151,6,.progression 10,5245000015,28496618⟩,
  ⟨151,152,6,.progression 10,4152268261,22234112⟩,
  ⟨152,153,6,.progression 10,3989395024,21163534⟩,
  ⟨153,154,6,.progression 10,3043564438,16006707⟩,
  ⟨154,155,6,.progression 10,4351476138,22746595⟩,
  ⟨155,156,6,.progression 10,2791439147,14549145⟩,
  ⟨156,157,6,.progression 10,4635953864,24138035⟩,
  ⟨157,158,6,.progression 10,3174974426,16557395⟩,
  ⟨158,159,6,.progression 10,3662534308,19165782⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62807357400 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3492549334,18399418⟩,
  ⟨160,161,6,.progression 10,3892740793,20694008⟩,
  ⟨161,162,6,.progression 10,4780146376,25708535⟩,
  ⟨162,163,6,.progression 10,4055618521,22126903⟩,
  ⟨163,192,6,.progression 10,2918332294,16160142⟩,
  ⟨192,193,6,.progression 10,3716282967,20968483⟩,
  ⟨193,194,6,.progression 10,3562147932,20491178⟩,
  ⟨194,195,6,.progression 10,3866439985,22640962⟩,
  ⟨195,196,6,.progression 10,2450801657,14749727⟩,
  ⟨196,197,6,.progression 10,5459965854,33768700⟩,
  ⟨197,198,6,.progression 10,3358979794,21359569⟩,
  ⟨198,199,6,.progression 10,4655221289,30433800⟩,
  ⟨199,200,6,.progression 10,3417938366,23092727⟩,
  ⟨200,201,5,.progression 10,3282502200,22861049⟩,
  ⟨201,202,5,.progression 10,3451541549,24900985⟩,
  ⟨202,256,5,.progression 10,3307727980,24701236⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 60031994313 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4319762190,33447202⟩,
  ⟨257,258,5,.progression 10,3044539987,24392988⟩,
  ⟨258,260,5,.progression 10,3961620019,33083643⟩,
  ⟨260,261,5,.progression 10,4300089036,37344628⟩,
  ⟨261,262,5,.progression 10,3152947312,28470078⟩,
  ⟨262,264,5,.progression 10,3250907724,30587418⟩,
  ⟨264,265,5,.progression 10,5129681430,50174560⟩,
  ⟨265,266,4,.progression 10,3198397542,32691221⟩,
  ⟨266,267,4,.progression 10,3673514244,39218044⟩,
  ⟨267,269,4,.progression 10,2927660701,32690455⟩,
  ⟨269,270,4,.progression 10,3937311053,45798381⟩,
  ⟨270,271,4,.progression 10,3940343611,48040083⟩,
  ⟨271,273,4,.progression 10,3785475403,48112111⟩,
  ⟨273,274,4,.progression 10,3949257641,52594264⟩,
  ⟨274,275,4,.progression 10,3627368590,50519690⟩,
  ⟨275,277,4,.progression 9,3633988685,52726799⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 60472756733 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,2,.progression 9,3626189172,54933969⟩,
  ⟨278,279,3,.progression 9,3610271077,57170147⟩,
  ⟨279,281,3,.progression 9,3977557272,66044871⟩,
  ⟨281,282,3,.progression 9,3306108728,57323939⟩,
  ⟨282,283,3,.geometry,3891220640,64452448⟩,
  ⟨283,284,3,.geometry,3614058020,56794967⟩,
  ⟨284,286,3,.geometry,3692611875,55104399⟩,
  ⟨286,287,1,.geometry,4064164406,57337029⟩,
  ⟨287,288,1,.geometry,3476680995,46387132⟩,
  ⟨288,290,1,.geometry,3921374472,49622893⟩,
  ⟨290,291,1,.geometry,3102249381,37221965⟩,
  ⟨291,320,1,.geometry,4144138138,47078813⟩,
  ⟨320,322,1,.geometry,3450230120,37042210⟩,
  ⟨322,323,1,.geometry,3479348677,35421953⟩,
  ⟨323,325,1,.geometry,4130704356,39766069⟩,
  ⟨325,326,1,.geometry,4028954113,36548692⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 60314112938 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3795004393,32555237⟩,
  ⟨327,328,1,.geometry,3575613831,29008436⟩,
  ⟨328,330,0,.geometry,3635736579,27914085⟩,
  ⟨330,331,0,.geometry,3672028023,26690587⟩,
  ⟨331,332,0,.geometry,3575844541,24598338⟩,
  ⟨332,334,0,.geometry,4077861746,26587421⟩,
  ⟨334,335,0,.geometry,3795110162,23433359⟩,
  ⟨335,336,0,.geometry,3691377053,21569318⟩,
  ⟨336,340,0,.geometry,3589271366,19829981⟩,
  ⟨340,341,0,.geometry,4093951749,21415833⟩,
  ⟨341,345,0,.geometry,3927520390,19426993⟩,
  ⟨345,349,0,.geometry,3536731779,16519926⟩,
  ⟨349,352,0,.geometry,3839314890,16964750⟩,
  ⟨352,384,0,.geometry,3901749313,16301986⟩,
  ⟨384,389,0,.geometry,3578636208,14080121⟩,
  ⟨389,394,0,.geometry,3954004625,14719718⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 60591372737 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,4022104782,14099935⟩,
  ⟨398,402,12,.geometry,4037340939,13390402⟩,
  ⟨402,407,12,.geometry,3968225002,12453520⟩,
  ⟨407,411,12,.geometry,3674897983,10938305⟩,
  ⟨411,418,12,.geometry,3931810128,11067088⟩,
  ⟨418,452,12,.geometry,3743058821,9983541⟩,
  ⟨452,458,12,.geometry,4141506999,10440892⟩,
  ⟨458,463,12,.geometry,3748028381,8931967⟩,
  ⟨463,470,12,.geometry,3839351497,8652957⟩,
  ⟨470,475,12,.geometry,4326948279,9207054⟩,
  ⟨475,482,12,.geometry,3907432408,7853423⟩,
  ⟨482,516,12,.geometry,3989130287,7565600⟩,
  ⟨516,522,12,.geometry,3904146515,6994973⟩,
  ⟨522,528,12,.geometry,3952106099,6684445⟩,
  ⟨528,533,12,.geometry,4368176183,6961358⟩,
  ⟨533,540,12,.geometry,3857510931,5795220⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 63562795914 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3968664108,5621739⟩,
  ⟨546,581,12,.geometry,4179255218,5575654⟩,
  ⟨581,589,12,.geometry,4207892294,5285444⟩,
  ⟨589,596,12,.geometry,4142783755,4895587⟩,
  ⟨596,604,12,.geometry,4332015802,4814340⟩,
  ⟨604,611,12,.geometry,4296250127,4493318⟩,
  ⟨611,647,12,.geometry,4160974078,4085324⟩,
  ⟨647,654,12,.geometry,4277973717,3946458⟩,
  ⟨654,662,12,.geometry,4253355957,3685902⟩,
  ⟨662,674,12,.geometry,4565710235,3710459⟩,
  ⟨674,716,12,.geometry,4443824605,3384690⟩,
  ⟨716,728,11,.geometry,4589561551,3286097⟩,
  ⟨728,769,11,.geometry,4528611873,3060185⟩,
  ⟨769,782,11,.geometry,4489101534,2859058⟩,
  ⟨782,794,11,.geometry,4407634000,2650764⟩,
  ⟨794,795,11,.off,300626592,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 65205590465 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,11,.off,4591066267,0⟩,
  ⟨837,852,11,.off,4640236688,0⟩,
  ⟨852,866,11,.off,4680673464,0⟩,
  ⟨866,910,11,.off,4694932015,0⟩,
  ⟨910,924,11,.off,4714434090,0⟩,
  ⟨924,968,11,.off,4909155222,0⟩,
  ⟨968,981,11,.off,4857649935,0⟩,
  ⟨981,1024,11,.off,4973864689,0⟩,
  ⟨1024,1037,11,.off,4860505965,0⟩,
  ⟨1037,1051,11,.off,5160384538,0⟩,
  ⟨1051,1097,11,.off,5002198176,0⟩,
  ⟨1097,1155,11,.off,5029303078,0⟩,
  ⟨1155,1163,11,.off,1345165954,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 170509 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 170509 59459570081 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149464402585 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68324790065) (y := 81139612520) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 236206411075 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86742008490) (y := 149464402585) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 122839351713 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62807357400) (y := 60031994313) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 185253849352 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62414497639) (y := 122839351713) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 421460260427 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 236206411075) (y := 185253849352) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 120905485675 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 60314112938) (y := 60591372737) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 181378242408 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 60472756733) (y := 120905485675) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_170509 (atoms : Atoms) : Ideal.Paid params 45110 170509 124665160546 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 170509)
    (x := 65205590465) (y := 59459570081) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_170509 (atoms : Atoms) : Ideal.Paid params 20670 170509 188227956460 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 170509)
    (x := 63562795914) (y := 124665160546) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_170509 atoms)

private theorem M1996_170509 (atoms : Atoms) : Ideal.Paid params 1996 170509 369606198868 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 170509)
    (x := 181378242408) (y := 188227956460) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_170509 atoms)

private theorem M29_170509 (atoms : Atoms) : Ideal.Paid params 29 170509 791066459295 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 170509)
    (x := 421460260427) (y := 369606198868) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_170509 atoms)

private theorem budget : ticks 208798546230 ≤ params.sharpMainLo - ticks 791066459295 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 208798546230 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 791066459295) (amount := 208798546230)
    valid logRange (M29_170509 atoms) budget

end Ideal.G216
