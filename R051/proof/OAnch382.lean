import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G382 and Blocks.VerifiedGroups.V382. -/
namespace Ideal.G382

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4553838211847392,4576607402906628,29,343506⟩
def heads : Array DesignQuote := #[
  ⟨1,4,6705951772627275062,2237583982011085394,6501587512336435044252420⟩,
  ⟨1,5,12991877534211514547,3544309535810210067,6039464870528208043558008⟩,
  ⟨2,5,16721734382138080973,4008270518956865568,5927918025953808422700736⟩,
  ⟨2,6,30471996692275362418,6297609642284152249,5578338182689395325192679⟩,
  ⟨2,7,49143839400360945080,9239944484771170050,5297479163314567708391333⟩,
  ⟨2,8,73559553063046219838,12889833174111013172,5089415324976929454552039⟩,
  ⟨3,8,110982465441512655204,16808519358625436196,5021796086538362801269918⟩,
  ⟨4,8,164231519717868431898,21680599091985093916,5005687285593669674204829⟩,
  ⟨5,8,222816515842440483818,26400627937360124174,5000933868921465144906934⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17891332132,640663752⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16700824959,562427968⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13923032864,398623730⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12534176077,327140738⟩,
  ⟨22,24,8,.progression 5,11938961154,298743426⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10903821282,252577329⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86372325411 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9649742888,202160025⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8655161160,166503807⟩,
  ⟨35,66,8,.progression 5,8370162372,157035891⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7611519326,132506196⟩,
  ⟨70,72,7,.progression 4,7176514925,119324806⟩,
  ⟨72,75,7,.progression 4,6979282528,113635527⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6444379262,98949964⟩,
  ⟨79,80,7,.progression 3,6132223590,90614938⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5714328984,79894702⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67893940891 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5240498917,68684948⟩,
  ⟨84,85,7,.progression 2,9967819467,125904898⟩,
  ⟨85,86,7,.progression 2,9412657208,113518048⟩,
  ⟨86,87,7,.progression 2,4497371789,52328514⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7877987663,82693358⟩,
  ⟨90,91,7,.progression 1,3708478879,37210112⟩,
  ⟨91,92,7,.progression 1,3654356421,36269954⟩,
  ⟨92,93,7,.progression 1,6775027235,63760575⟩,
  ⟨93,94,7,.progression 0,3236766409,29488777⟩,
  ⟨94,95,7,.progression 0,3118283810,27587586⟩,
  ⟨95,96,7,.progression 0,5981381439,51241679⟩,
  ⟨96,97,7,.progression 0,5649263431,46357163⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10436584666,80930166⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80372453112 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 0,2411804181,17740762⟩,
  ⟨129,130,6,.progression 12,6749435254,47356069⟩,
  ⟨130,131,6,.progression 12,6428986756,43447734⟩,
  ⟨131,132,6,.progression 12,2029662864,13170921⟩,
  ⟨132,133,6,.progression 12,3920395642,24810963⟩,
  ⟨133,134,6,.progression 12,5616535449,34420044⟩,
  ⟨134,135,6,.progression 12,3616526816,21644868⟩,
  ⟨135,136,6,.progression 12,1740641076,10159194⟩,
  ⟨136,137,6,.progression 12,6544972716,36768384⟩,
  ⟨137,138,6,.progression 12,1543287871,8380860⟩,
  ⟨138,139,6,.progression 12,4452736457,23674597⟩,
  ⟨139,140,6,.progression 12,4265295174,22186824⟩,
  ⟨140,141,6,.progression 12,4057767216,20619053⟩,
  ⟨141,142,6,.progression 12,3882550760,19359761⟩,
  ⟨142,143,6,.progression 12,3692834457,18063701⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61315236424 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4700034980,22339406⟩,
  ⟨144,145,6,.progression 11,5587290460,25758962⟩,
  ⟨145,146,6,.progression 11,3174163615,14185569⟩,
  ⟨146,147,6,.progression 11,3063257426,13433947⟩,
  ⟨147,148,6,.progression 11,2923223953,12524516⟩,
  ⟨148,149,6,.progression 11,2782716499,11658203⟩,
  ⟨149,150,6,.progression 11,4452196898,18339108⟩,
  ⟨150,151,6,.progression 11,5086732988,20575534⟩,
  ⟨151,152,6,.progression 11,4022918982,16003387⟩,
  ⟨152,153,6,.progression 11,3861924724,15194127⟩,
  ⟨153,154,6,.progression 11,2943283057,11456192⟩,
  ⟨154,155,6,.progression 11,4203483909,16227540⟩,
  ⟨155,156,6,.progression 11,2694012211,10352016⟩,
  ⟨156,157,6,.progression 11,4468239486,17112094⟩,
  ⟨157,158,6,.progression 10,3056687319,11531570⟩,
  ⟨158,159,6,.progression 10,3522205890,13097769⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60792162337 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3354065608,12286673⟩,
  ⟨160,161,6,.progression 10,3733127368,13512112⟩,
  ⟨161,162,6,.progression 10,4577311304,16409294⟩,
  ⟨162,163,5,.progression 10,3875250103,13801738⟩,
  ⟨163,192,5,.progression 10,2782571697,9876663⟩,
  ⟨192,193,5,.progression 10,3534548992,12531617⟩,
  ⟨193,194,5,.progression 10,3379747377,11999781⟩,
  ⟨194,195,5,.progression 10,3660603022,13036106⟩,
  ⟨195,196,5,.progression 10,2312975995,8297290⟩,
  ⟨196,197,5,.progression 10,5137079168,18607145⟩,
  ⟨197,198,5,.progression 10,3150615132,11547814⟩,
  ⟨198,199,5,.progression 10,4353163195,16172309⟩,
  ⟨199,200,5,.progression 10,3184639137,12044828⟩,
  ⟨200,201,5,.progression 10,3053441545,11747956⟩,
  ⟨201,202,5,.progression 10,3205376405,12596685⟩,
  ⟨202,256,5,.progression 10,3066782754,12321126⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56568087939 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3998097302,16459754⟩,
  ⟨257,258,5,.progression 10,2813090826,11864095⟩,
  ⟨258,260,5,.progression 10,3652817496,15883132⟩,
  ⟨260,261,5,.progression 10,3956878326,17729129⟩,
  ⟨261,262,5,.progression 10,2895293641,13378905⟩,
  ⟨262,264,5,.progression 10,2978535342,14233170⟩,
  ⟨264,265,5,.progression 10,4689617958,23150132⟩,
  ⟨265,266,5,.progression 10,2920008317,14954691⟩,
  ⟨266,267,5,.progression 10,3353802722,17806533⟩,
  ⟨267,269,5,.progression 10,2672886270,14738618⟩,
  ⟨269,270,5,.progression 10,3594700883,20527734⟩,
  ⟨270,271,5,.progression 10,3597497859,21400447⟩,
  ⟨271,273,5,.progression 10,3456125739,21326414⟩,
  ⟨273,274,4,.progression 10,3604526863,23194919⟩,
  ⟨274,275,4,.progression 10,3304362288,22181444⟩,
  ⟨275,277,4,.progression 10,3303980441,23113749⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 55084165139 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3290494293,24056967⟩,
  ⟨278,279,4,.progression 10,3277560692,25013570⟩,
  ⟨279,281,4,.progression 10,3613780392,28870821⟩,
  ⟨281,282,4,.progression 10,3005929707,25039750⟩,
  ⟨282,283,4,.progression 10,3540798132,30855726⟩,
  ⟨283,284,4,.progression 10,3291236538,29937215⟩,
  ⟨284,286,4,.progression 10,3365516863,31926507⟩,
  ⟨286,287,4,.progression 10,3709982878,36848784⟩,
  ⟨287,288,3,.progression 9,3173360066,32969226⟩,
  ⟨288,290,3,.progression 9,3577134361,38796219⟩,
  ⟨290,291,3,.progression 9,2828163512,32028627⟩,
  ⟨291,320,3,.progression 9,3775505595,44695769⟩,
  ⟨320,322,3,.geometry,3141092381,38902739⟩,
  ⟨322,323,3,.geometry,3165410088,37201102⟩,
  ⟨323,325,3,.geometry,3755158627,41763409⟩,
  ⟨325,326,3,.geometry,3659612468,38384432⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 54708027456 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3444315857,34190396⟩,
  ⟨327,328,2,.geometry,3239480892,30465448⟩,
  ⟨328,330,2,.geometry,3284480632,29316131⟩,
  ⟨330,331,2,.geometry,3315640117,28031179⟩,
  ⟨331,332,2,.geometry,3227132966,25833842⟩,
  ⟨332,334,2,.geometry,3678279599,27922830⟩,
  ⟨334,335,2,.geometry,3421355696,24610348⟩,
  ⟨335,336,2,.geometry,3325914771,22652681⟩,
  ⟨336,340,1,.geometry,3229234764,20825981⟩,
  ⟨340,341,1,.geometry,3677727445,22491485⟩,
  ⟨341,345,1,.geometry,3522566636,20402750⟩,
  ⟨345,349,1,.geometry,3166690653,17349669⟩,
  ⟨349,352,1,.geometry,3431775362,17816835⟩,
  ⟨352,384,1,.geometry,3481417647,17120781⟩,
  ⟨384,389,1,.geometry,3186860018,14787318⟩,
  ⟨389,394,1,.geometry,3514588709,15459038⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54516738476 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3567686301,14808125⟩,
  ⟨398,402,1,.geometry,3584678092,14062954⟩,
  ⟨402,407,1,.geometry,3531915901,13079014⟩,
  ⟨407,411,0,.geometry,3271796040,11487693⟩,
  ⟨411,418,0,.geometry,3497314044,11622943⟩,
  ⟨418,452,0,.geometry,3326367012,10484973⟩,
  ⟨452,458,0,.geometry,3676795377,10965293⟩,
  ⟨458,463,0,.geometry,3324043413,9380579⟩,
  ⟨463,470,0,.geometry,3401438522,9087555⟩,
  ⟨470,475,0,.geometry,3829105959,9669479⟩,
  ⟨475,482,0,.geometry,3453867982,8247861⟩,
  ⟨482,516,0,.geometry,3521808930,7945579⟩,
  ⟨516,522,0,.geometry,3442557913,7346291⟩,
  ⟨522,528,0,.geometry,3480393155,7020165⟩,
  ⟨528,533,0,.geometry,3841574877,7310983⟩,
  ⟨533,540,0,.geometry,3387769552,6086275⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56297718832 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3480442724,5904079⟩,
  ⟨546,581,12,.geometry,3658772819,5855677⟩,
  ⟨581,589,12,.geometry,3661904679,5550889⟩,
  ⟨589,596,12,.geometry,3582915390,5141450⟩,
  ⟨596,604,12,.geometry,3722613537,5056119⟩,
  ⟨604,611,12,.geometry,3667944459,4718972⟩,
  ⟨611,647,12,.geometry,3527900210,4290486⟩,
  ⟨647,654,12,.geometry,3601802944,4144643⟩,
  ⟨654,662,12,.geometry,3555460727,3870999⟩,
  ⟨662,674,12,.geometry,3787931580,3896784⟩,
  ⟨674,716,12,.geometry,3658321260,3554653⟩,
  ⟨716,728,12,.geometry,3761875483,3451105⟩,
  ⟨728,769,12,.geometry,3709025846,3213845⟩,
  ⟨769,782,12,.geometry,3673646738,3002614⟩,
  ⟨782,795,12,.geometry,3849997974,2968792⟩,
  ⟨795,837,12,.geometry,3750669528,2728520⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 58718575525 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3787412304,2596976⟩,
  ⟨852,866,12,.geometry,3816824904,2464804⟩,
  ⟨866,910,12,.geometry,3824755281,2325887⟩,
  ⟨910,924,12,.geometry,3836821430,2196286⟩,
  ⟨924,968,12,.geometry,3991215145,2150105⟩,
  ⟨968,981,12,.geometry,3945147399,1997911⟩,
  ⟨981,1024,12,.geometry,4035124043,1920143⟩,
  ⟨1024,1037,12,.geometry,3938804118,1761869⟩,
  ⟨1037,1051,12,.geometry,4176985642,1753329⟩,
  ⟨1051,1097,12,.geometry,4044204076,1593331⟩,
  ⟨1097,1118,12,.geometry,2897388829,1080278⟩,
  ⟨1118,1155,12,.off,1163162199,0⟩,
  ⟨1155,1182,12,.off,4247919894,0⟩,
  ⟨1182,1238,11,.off,4233003859,0⟩,
  ⟨1238,1291,11,.off,4283991404,0⟩,
  ⟨1291,1345,11,.off,4233768502,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 60478369948 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4389766390,0⟩,
  ⟨1372,1377,11,.off,4319714101,0⟩,
  ⟨1377,1410,11,.off,4321753599,0⟩,
  ⟨1410,1415,11,.off,4458892340,0⟩,
  ⟨1415,1420,11,.off,4381044687,0⟩,
  ⟨1420,1425,11,.off,4535576282,0⟩,
  ⟨1425,1429,11,.off,4469808062,0⟩,
  ⟨1429,1433,11,.off,4500675084,0⟩,
  ⟨1433,1439,11,.off,4693140682,0⟩,
  ⟨1439,1443,11,.off,4754627550,0⟩,
  ⟨1443,1474,11,.off,2872728794,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 343506 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 343506 47697727571 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148266394003 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67893940891) (y := 80372453112) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234638719414 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86372325411) (y := 148266394003) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117360250276 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60792162337) (y := 56568087939) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178675486700 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61315236424) (y := 117360250276) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413314206114 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234638719414) (y := 178675486700) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 109224765932 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 54708027456) (y := 54516738476) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 164308931071 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 55084165139) (y := 109224765932) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 115016294357 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56297718832) (y := 58718575525) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_343506 (atoms : Atoms) : Ideal.Paid params 98458 343506 108176097519 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 343506)
    (x := 60478369948) (y := 47697727571) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_343506 (atoms : Atoms) : Ideal.Paid params 20670 343506 223192391876 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 343506)
    (x := 115016294357) (y := 108176097519) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_343506 atoms)

private theorem M1996_343506 (atoms : Atoms) : Ideal.Paid params 1996 343506 387501322947 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 343506)
    (x := 164308931071) (y := 223192391876) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_343506 atoms)

private theorem M29_343506 (atoms : Atoms) : Ideal.Paid params 29 343506 800815529061 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 343506)
    (x := 413314206114) (y := 387501322947) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_343506 atoms)

private theorem budget : ticks 199127539810 ≤ params.sharpMainLo - ticks 800815529061 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 199127539810 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 800815529061) (amount := 199127539810)
    valid logRange (M29_343506 atoms) budget

end Ideal.G382
