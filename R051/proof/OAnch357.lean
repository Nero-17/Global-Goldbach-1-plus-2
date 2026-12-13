import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G357 and Blocks.VerifiedGroups.V357. -/
namespace Ideal.G357

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4020000000000000,4040100000000000,29,343506⟩
def heads : Array DesignQuote := #[
  ⟨1,4,7137337411760617306,2381524860022370228,6501587525893653404275428⟩,
  ⟨1,5,13827629013643947905,3772310375389764914,6039464883121800588775459⟩,
  ⟨2,5,17797422828348287582,4266117367362907298,5927918038314801633309950⟩,
  ⟨2,6,32432222442458995232,6702726709875952427,5578338194321438835377861⟩,
  ⟨2,7,52305201693290747688,9834338139984108553,5297479174360959322509345⟩,
  ⟨2,8,78291548106924479373,13719019439036346316,5089415335589462894214100⟩,
  ⟨3,8,118121829256935773963,17889789627809119150,5021796097009895480869816⟩,
  ⟨4,8,174796327824263804772,23075283936978562635,5005687296031612014289806⟩,
  ⟨5,8,237150022413454028287,28098946121572995179,5000933879349495581528492⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17893316970,642092878⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16702822105,563872142⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13925062458,399687438⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12536224421,328222139⟩,
  ⟨22,24,8,.progression 5,11941018138,299832993⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10905894357,253682125⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86391728164 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9651837605,203285346⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 5,8657222113,167647410⟩,
  ⟨35,66,7,.progression 4,8371940336,158108363⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7613153492,133318451⟩,
  ⟨70,72,7,.progression 4,7178157452,120144077⟩,
  ⟨72,75,7,.progression 4,6980929210,114458214⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6446037443,99635728⟩,
  ⟨79,80,7,.progression 3,6133888957,91166840⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5716004629,80452416⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67917388082 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5242186999,69249762⟩,
  ⟨84,85,7,.progression 2,9971210134,126594761⟩,
  ⟨85,86,7,.progression 2,9416064227,114213880⟩,
  ⟨86,87,7,.progression 2,4499081817,52678802⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7881445875,83302033⟩,
  ⟨90,91,7,.progression 1,3710216556,37517225⟩,
  ⟨91,92,7,.progression 1,3656096314,36577760⟩,
  ⟨92,93,7,.progression 1,6778528569,64383182⟩,
  ⟨93,94,7,.progression 0,3238523603,29677015⟩,
  ⟨94,95,7,.progression 0,3120046386,27776918⟩,
  ⟨95,96,7,.progression 0,5984918653,51622798⟩,
  ⟨96,97,7,.progression 0,5652816904,46741610⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 0,10443413767,81708387⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80416593937 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 0,2413094159,17937620⟩,
  ⟨129,130,6,.progression 12,6753328200,47685192⟩,
  ⟨130,131,6,.progression 12,6432895839,43779372⟩,
  ⟨131,132,6,.progression 12,2030971899,13282404⟩,
  ⟨132,133,6,.progression 12,3923021490,25035138⟩,
  ⟨133,134,6,.progression 12,5620489518,34758690⟩,
  ⟨134,135,6,.progression 12,3619170587,21871833⟩,
  ⟨135,136,6,.progression 12,1741967191,10273335⟩,
  ⟨136,137,6,.progression 12,6550304586,37229236⟩,
  ⟨137,138,6,.progression 12,1544627308,8497084⟩,
  ⟨138,139,6,.progression 12,4456767784,24025299⟩,
  ⟨139,140,6,.progression 12,4269340846,22539765⟩,
  ⟨140,141,6,.progression 12,4061829498,20974591⟩,
  ⟨141,142,6,.progression 12,3886627773,19717599⟩,
  ⟨142,143,6,.progression 11,3696928170,18284460⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61367256466 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4705513966,22609857⟩,
  ⟨144,145,6,.progression 11,5594167125,26099648⟩,
  ⟨145,146,6,.progression 11,3178307826,14391691⟩,
  ⟨146,147,6,.progression 11,3067413594,13641189⟩,
  ⟨147,148,6,.progression 11,2927395783,12733228⟩,
  ⟨148,149,6,.progression 11,2786904842,11868467⟩,
  ⟨149,150,6,.progression 11,4459200331,18691692⟩,
  ⟨150,151,6,.progression 11,5095170052,21001729⟩,
  ⟨151,152,6,.progression 11,4029979163,16361303⟩,
  ⟨152,153,6,.progression 11,3869007840,15554197⟩,
  ⟨153,154,6,.progression 11,2948971349,11746297⟩,
  ⟨154,155,6,.progression 11,4212049478,16665811⟩,
  ⟨155,156,6,.progression 11,2699740367,10645867⟩,
  ⟨156,157,6,.progression 10,4478306120,17474132⟩,
  ⟨157,158,6,.progression 10,3063902208,11766193⟩,
  ⟨158,159,6,.progression 10,3530891341,13381046⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60901553732 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3362784358,12572038⟩,
  ⟨160,161,6,.progression 10,3743336732,13847389⟩,
  ⟨161,162,5,.progression 10,4587480514,16843416⟩,
  ⟨162,163,5,.progression 10,3883670349,14190387⟩,
  ⟨163,192,5,.progression 10,2788909490,10169999⟩,
  ⟨192,193,5,.progression 10,3543032988,12925480⟩,
  ⟨193,194,5,.progression 10,3388262491,12396190⟩,
  ⟨194,195,5,.progression 10,3670212231,13484496⟩,
  ⟨195,196,5,.progression 10,2319410192,8598513⟩,
  ⟨196,197,5,.progression 10,5152152679,19314941⟩,
  ⟨197,198,5,.progression 10,3160342344,12005863⟩,
  ⟨198,199,5,.progression 10,4367264353,16838087⟩,
  ⟨199,200,5,.progression 10,3195530383,12560584⟩,
  ⟨200,201,5,.progression 10,3064369976,12266755⟩,
  ⟨201,202,5,.progression 10,3217443237,13171095⟩,
  ⟨202,256,5,.progression 10,3078892813,12899074⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56737179437 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4014671159,17252790⟩,
  ⟨257,258,5,.progression 10,2825285718,12448989⟩,
  ⟨258,260,5,.progression 10,3669512816,16686114⟩,
  ⟨260,261,5,.progression 10,3975868996,18644851⟩,
  ⟨261,262,5,.progression 10,2909867839,14083415⟩,
  ⟨262,264,5,.progression 10,2994288889,14996646⟩,
  ⟨264,265,5,.progression 10,4715588120,24411730⟩,
  ⟨265,266,5,.progression 10,2937009150,15782697⟩,
  ⟨266,267,5,.progression 10,3374276482,18806100⟩,
  ⟨267,269,5,.progression 10,2690009798,15576674⟩,
  ⟨269,270,5,.progression 10,3618752510,21707459⟩,
  ⟨270,271,5,.progression 10,3622789169,22644081⟩,
  ⟨271,273,4,.progression 10,3479390720,22576867⟩,
  ⟨273,274,4,.progression 10,3623889139,24567387⟩,
  ⟨274,275,4,.progression 10,3322984730,23504376⟩,
  ⟨275,277,4,.progression 10,3323480014,24501911⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 55405857336 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3310880684,25511467⟩,
  ⟨278,279,4,.progression 10,3298837233,26534788⟩,
  ⟨279,281,4,.progression 10,3638421499,30636505⟩,
  ⟨281,282,4,.progression 10,3027357248,26578232⟩,
  ⟨282,283,4,.progression 10,3567265615,32760117⟩,
  ⟨283,284,4,.progression 10,3316964312,31792086⟩,
  ⟨284,286,4,.progression 10,3392995562,33911459⟩,
  ⟨286,287,3,.progression 9,3732722875,39086772⟩,
  ⟨287,288,3,.progression 9,3192134290,34974198⟩,
  ⟨288,290,3,.progression 9,3599298820,41167950⟩,
  ⟨290,291,3,.progression 9,2846512885,33995991⟩,
  ⟨291,320,3,.progression 9,3801174184,47453368⟩,
  ⟨320,322,3,.geometry,3163493995,38768220⟩,
  ⟨322,323,3,.geometry,3189011421,37072466⟩,
  ⟨323,325,3,.geometry,3784482526,41618999⟩,
  ⟨325,326,3,.geometry,3689611410,38251705⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 55111278882 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3468492068,34072172⟩,
  ⟨327,328,2,.geometry,3257103770,30360104⟩,
  ⟨328,330,2,.geometry,3303206768,29214761⟩,
  ⟨330,331,2,.geometry,3335479315,27934252⟩,
  ⟨331,332,2,.geometry,3247394315,25744513⟩,
  ⟨332,334,2,.geometry,3702468992,27826277⟩,
  ⟨334,335,1,.geometry,3444474594,24525249⟩,
  ⟨335,336,1,.geometry,3346518388,22574352⟩,
  ⟨336,340,1,.geometry,3250058589,20753969⟩,
  ⟨340,341,1,.geometry,3702564091,22413714⟩,
  ⟨341,345,1,.geometry,3547494446,20332201⟩,
  ⟨345,349,1,.geometry,3190185580,17289677⟩,
  ⟨349,352,1,.geometry,3458416377,17755228⟩,
  ⟨352,384,1,.geometry,3509690201,17061581⟩,
  ⟨384,389,1,.geometry,3214005781,14736186⟩,
  ⟨389,394,1,.geometry,3545852182,15405584⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54891405277 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3600929931,14756922⟩,
  ⟨398,402,1,.geometry,3619599450,14014327⟩,
  ⟨402,407,0,.geometry,3557523627,13033789⟩,
  ⟨407,411,0,.geometry,3292731885,11447971⟩,
  ⟨411,418,0,.geometry,3520790260,11582753⟩,
  ⟨418,452,0,.geometry,3349737973,10448718⟩,
  ⟨452,458,0,.geometry,3703877546,10927378⟩,
  ⟨458,463,0,.geometry,3349694471,9348143⟩,
  ⟨463,470,0,.geometry,3428912003,9056132⟩,
  ⟨470,475,0,.geometry,3861502295,9636044⟩,
  ⟨475,482,0,.geometry,3484447038,8219341⟩,
  ⟨482,516,0,.geometry,3554442746,7918105⟩,
  ⟨516,522,0,.geometry,3475892800,7320889⟩,
  ⟨522,528,0,.geometry,3515607814,6995891⟩,
  ⟨528,533,0,.geometry,3882219512,7285703⟩,
  ⟨533,540,0,.geometry,3425209779,6065230⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56781176466 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3516667718,5883664⟩,
  ⟨546,581,12,.geometry,3683070814,5835430⟩,
  ⟨581,589,12,.geometry,3687393349,5531695⟩,
  ⟨589,596,12,.geometry,3609052063,5123673⟩,
  ⟨596,604,12,.geometry,3751062632,5038637⟩,
  ⟨604,611,12,.geometry,3697276033,4702656⟩,
  ⟨611,647,12,.geometry,3557454380,4275651⟩,
  ⟨647,654,12,.geometry,3633369034,4130312⟩,
  ⟨654,662,12,.geometry,3588040992,3857614⟩,
  ⟨662,674,12,.geometry,3824241092,3883311⟩,
  ⟨674,716,12,.geometry,3694991388,3542363⟩,
  ⟨716,728,12,.geometry,3801293504,3439173⟩,
  ⟨728,769,12,.geometry,3749612769,3202733⟩,
  ⟨769,782,12,.geometry,3715641283,2992233⟩,
  ⟨782,795,12,.geometry,3895934255,2958528⟩,
  ⟨795,837,12,.geometry,3797346687,2719087⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 59269564753 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3836570850,2587998⟩,
  ⟨852,866,12,.geometry,3868482584,2456283⟩,
  ⟨866,910,12,.geometry,3878694693,2317846⟩,
  ⟨910,924,12,.geometry,3893174199,2188694⟩,
  ⟨924,968,12,.geometry,4052225364,2142673⟩,
  ⟨968,981,12,.geometry,4007905144,1991004⟩,
  ⟨981,1024,12,.geometry,4101884979,1913506⟩,
  ⟨1024,1037,12,.geometry,4006508445,1755778⟩,
  ⟨1037,1051,12,.geometry,4251592266,1747269⟩,
  ⟨1051,1092,12,.geometry,3510973724,1359478⟩,
  ⟨1092,1097,12,.off,607798913,0⟩,
  ⟨1097,1155,11,.off,4138207395,0⟩,
  ⟨1155,1182,11,.off,4299861830,0⟩,
  ⟨1182,1238,11,.off,4282225791,0⟩,
  ⟨1238,1291,11,.off,4335965089,0⟩,
  ⟨1291,1345,11,.off,4287360127,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 61379891922 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4447713075,0⟩,
  ⟨1372,1377,11,.off,4379174561,0⟩,
  ⟨1377,1410,11,.off,4383693247,0⟩,
  ⟨1410,1415,11,.off,4525470073,0⟩,
  ⟨1415,1420,11,.off,4449105794,0⟩,
  ⟨1420,1425,11,.off,4608880745,0⟩,
  ⟨1425,1429,11,.off,4544906842,0⟩,
  ⟨1429,1433,11,.off,4579258605,0⟩,
  ⟨1433,1439,11,.off,4778248583,0⟩,
  ⟨1439,1443,11,.off,4844120564,0⟩,
  ⟨1443,1474,11,.off,2928441731,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 343506 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 343506 48469013820 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148333982019 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67917388082) (y := 80416593937) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234725710183 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86391728164) (y := 148333982019) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117638733169 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60901553732) (y := 56737179437) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 179005989635 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61367256466) (y := 117638733169) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413731699818 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234725710183) (y := 179005989635) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 110002684159 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 55111278882) (y := 54891405277) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 165408541495 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 55405857336) (y := 110002684159) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 116050741219 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56781176466) (y := 59269564753) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_343506 (atoms : Atoms) : Ideal.Paid params 98458 343506 109848905742 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 343506)
    (x := 61379891922) (y := 48469013820) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_343506 (atoms : Atoms) : Ideal.Paid params 20670 343506 225899646961 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 343506)
    (x := 116050741219) (y := 109848905742) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_343506 atoms)

private theorem M1996_343506 (atoms : Atoms) : Ideal.Paid params 1996 343506 391308188456 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 343506)
    (x := 165408541495) (y := 225899646961) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_343506 atoms)

private theorem M29_343506 (atoms : Atoms) : Ideal.Paid params 29 343506 805039888274 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 343506)
    (x := 413731699818) (y := 391308188456) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_343506 atoms)

private theorem budget : ticks 194899531861 ≤ params.sharpMainLo - ticks 805039888274 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 194899531861 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 805039888274) (amount := 194899531861)
    valid logRange (M29_343506 atoms) budget

end Ideal.G357
