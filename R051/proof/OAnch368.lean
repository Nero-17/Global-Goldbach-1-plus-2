import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G368 and Blocks.VerifiedGroups.V368. -/
namespace Ideal.G368

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4246711247457994,4267944803695283,29,343506⟩
def heads : Array DesignQuote := #[
  ⟨1,4,6944210445329555443,2317083994005807560,6501587519824224737991776⟩,
  ⟨1,5,13453471570719076593,3670236720164054756,6039464877483777391418831⟩,
  ⟨1,6,23052964009387963192,5490151117030820930,5752630133962120417683900⟩,
  ⟨2,5,17315848045957960917,4150681957766308817,5927918032780910790521913⟩,
  ⟨2,6,31554649301291512008,6521359922105912122,5578338189113891353782466⟩,
  ⟨2,7,50889891931512155131,9568234150444257495,5297479169415602233667012⟩,
  ⟨2,8,76173082026676015867,13347801187910781458,5089415330838339694007015⟩,
  ⟨3,8,114925608661476237938,17405715933756095016,5021796092321896885752268⟩,
  ⟨4,8,170066570661160706878,22450897727353604695,5005687291358651472270469⟩,
  ⟨5,8,230733057283638427736,27338626356441553264,5000933874680972497800430⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,9,.progression 7,17892428378,641453073⟩,
  ⟨10,11,10,.geometry,0,0⟩,
  ⟨11,12,9,.progression 7,16701928003,563225600⟩,
  ⟨12,13,10,.geometry,0,0⟩,
  ⟨13,14,10,.geometry,0,0⟩,
  ⟨14,15,10,.geometry,0,0⟩,
  ⟨15,16,10,.geometry,0,0⟩,
  ⟨16,17,10,.geometry,0,0⟩,
  ⟨17,18,9,.progression 6,13924153830,399211227⟩,
  ⟨18,19,10,.geometry,0,0⟩,
  ⟨19,20,10,.geometry,0,0⟩,
  ⟨20,22,9,.progression 6,12535307398,327738006⟩,
  ⟨22,24,9,.progression 6,11940097247,299345205⟩,
  ⟨24,25,10,.geometry,0,0⟩,
  ⟨25,27,9,.progression 6,10904966262,253187519⟩,
  ⟨27,28,10,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86383041748 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,10,.geometry,0,0⟩,
  ⟨29,31,9,.progression 6,9650899821,202781551⟩,
  ⟨31,32,10,.geometry,0,0⟩,
  ⟨32,33,10,.geometry,0,0⟩,
  ⟨33,35,9,.progression 6,8656328715,167135431⟩,
  ⟨35,66,8,.progression 6,8371214883,157670687⟩,
  ⟨66,67,10,.geometry,0,0⟩,
  ⟨67,70,8,.progression 5,7612421892,132954813⟩,
  ⟨70,72,8,.progression 5,7177422109,119777298⟩,
  ⟨72,75,8,.progression 5,6980192007,114089905⟩,
  ⟨75,76,10,.geometry,0,0⟩,
  ⟨76,79,8,.progression 4,6445295092,99390479⟩,
  ⟨79,80,8,.progression 4,6133143389,90919759⟩,
  ⟨80,81,10,.geometry,0,0⟩,
  ⟨81,82,8,.progression 4,5715254460,80202733⟩,
  ⟨82,83,10,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67907095024 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,8,.progression 4,5241431262,68996901⟩,
  ⟨84,85,8,.progression 3,9969692167,126285917⟩,
  ⟨85,86,8,.progression 3,9414538939,113902363⟩,
  ⟨86,87,8,.progression 3,4498316255,52521981⟩,
  ⟨87,88,10,.geometry,0,0⟩,
  ⟨88,89,10,.geometry,0,0⟩,
  ⟨89,90,8,.progression 1,7879897668,83029535⟩,
  ⟨90,91,8,.progression 1,3709438616,37379734⟩,
  ⟨91,92,8,.progression 1,3655317381,36439958⟩,
  ⟨92,93,8,.progression 1,6776961058,64104448⟩,
  ⟨93,94,8,.progression 0,3237736925,29592743⟩,
  ⟨94,95,8,.progression 0,3119257299,27692156⟩,
  ⟨95,96,8,.progression 0,5983335078,51452175⟩,
  ⟨96,97,8,.progression 0,5651226050,46569497⟩,
  ⟨97,98,10,.geometry,0,0⟩,
  ⟨98,99,8,.progression 0,10440535206,81359985⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80397011297 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,10,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2412516649,17849489⟩,
  ⟨129,130,7,.progression 13,6751585368,47537847⟩,
  ⟨130,131,7,.progression 13,6431145782,43630901⟩,
  ⟨131,132,7,.progression 13,2030385857,13232494⟩,
  ⟨132,133,7,.progression 13,3921845925,24934777⟩,
  ⟨133,134,7,.progression 13,5618719321,34607082⟩,
  ⟨134,135,7,.progression 13,3617986998,21770223⟩,
  ⟨135,136,7,.progression 13,1741373503,10222236⟩,
  ⟨136,137,7,.progression 13,6547917562,37022917⟩,
  ⟨137,138,7,.progression 13,1544027656,8445052⟩,
  ⟨138,139,7,.progression 13,4454963000,23868293⟩,
  ⟨139,140,7,.progression 13,4267529640,22381757⟩,
  ⟨140,141,7,.progression 13,4060010856,20815420⟩,
  ⟨141,142,7,.progression 13,3884802536,19557399⟩,
  ⟨142,143,7,.progression 12,3695095456,18194303⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61343976299 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,7,.progression 12,4703061080,22488779⟩,
  ⟨144,145,7,.progression 12,5591088512,25947126⟩,
  ⟨145,146,7,.progression 12,3176452505,14299412⟩,
  ⟨146,147,7,.progression 12,3065552920,13548409⟩,
  ⟨147,148,7,.progression 12,2925528097,12639790⟩,
  ⟨148,149,7,.progression 12,2785029763,11774334⟩,
  ⟨149,150,7,.progression 12,4456064966,18533844⟩,
  ⟨150,151,7,.progression 12,5091392864,20810926⟩,
  ⟨151,152,7,.progression 12,4026818392,16201068⟩,
  ⟨152,153,7,.progression 12,3865836801,15392997⟩,
  ⟨153,154,7,.progression 12,2946424758,11616420⟩,
  ⟨154,155,7,.progression 12,4208214760,16469602⟩,
  ⟨155,156,7,.progression 12,2697175930,10514312⟩,
  ⟨156,157,7,.progression 11,4473799391,17328038⟩,
  ⟨157,158,7,.progression 11,3060672175,11661155⟩,
  ⟨158,159,7,.progression 11,3527002953,13254226⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60852596305 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,7,.progression 11,3358881062,12444283⟩,
  ⟨160,161,7,.progression 11,3738766104,13697289⟩,
  ⟨161,162,6,.progression 11,4583256657,16649064⟩,
  ⟨162,163,6,.progression 11,3879900691,14016393⟩,
  ⟨163,192,6,.progression 11,2786072124,10038675⟩,
  ⟨192,193,6,.progression 11,3539234789,12749151⟩,
  ⟨193,194,6,.progression 11,3384450361,12218722⟩,
  ⟨194,195,6,.progression 11,3665910286,13283756⟩,
  ⟨195,196,6,.progression 11,2316529667,8463659⟩,
  ⟨196,197,6,.progression 11,5145404421,18998068⟩,
  ⟨197,198,6,.progression 11,3155987570,11800799⟩,
  ⟨198,199,6,.progression 11,4360951408,16540025⟩,
  ⟨199,200,6,.progression 11,3190654483,12329685⟩,
  ⟨200,201,6,.progression 11,3059477429,12034494⟩,
  ⟨201,202,6,.progression 11,3212041039,12913937⟩,
  ⟨202,256,6,.progression 11,3073471263,12640333⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56661807687 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,6,.progression 11,4007251212,16897756⟩,
  ⟨257,258,6,.progression 11,2819826189,12187138⟩,
  ⟨258,260,6,.progression 11,3662038491,16326627⟩,
  ⟨260,261,6,.progression 11,3967367066,18234892⟩,
  ⟨261,262,6,.progression 11,2903343119,13768013⟩,
  ⟨262,264,6,.progression 11,2987236186,14654845⟩,
  ⟨264,265,6,.progression 11,4703961543,23846926⟩,
  ⟨265,266,6,.progression 11,2929398050,15412007⟩,
  ⟨266,267,6,.progression 11,3365110588,18358604⟩,
  ⟨267,269,6,.progression 11,2682343769,15201485⟩,
  ⟨269,270,6,.progression 11,3607984841,21179308⟩,
  ⟨270,271,6,.progression 11,3611466507,22087318⟩,
  ⟨271,273,6,.progression 11,3470140355,22017052⟩,
  ⟨273,274,5,.progression 11,3615220845,23952947⟩,
  ⟨274,275,5,.progression 11,3314647652,22912113⟩,
  ⟨275,277,5,.progression 11,3314750253,23880445⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 55263004142 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,5,.progression 11,3301753904,24860302⟩,
  ⟨278,279,5,.progression 11,3289311942,25853754⟩,
  ⟨279,281,5,.progression 11,3627389926,29846026⟩,
  ⟨281,282,5,.progression 11,3017764356,25889469⟩,
  ⟨282,283,5,.progression 11,3555416392,31907541⟩,
  ⟨283,284,5,.progression 11,3305446249,30961679⟩,
  ⟨284,286,5,.progression 11,3380693628,33022816⟩,
  ⟨286,287,4,.progression 10,3723363758,38089393⟩,
  ⟨287,288,4,.progression 10,3183729261,34076593⟩,
  ⟨288,290,4,.progression 10,3589376017,40106150⟩,
  ⟨290,291,4,.progression 10,2838298057,33115222⟩,
  ⟨291,320,4,.progression 10,3789682618,46218819⟩,
  ⟨320,322,4,.geometry,3153465021,38827409⟩,
  ⟨322,323,4,.geometry,3178445344,37129066⟩,
  ⟨323,325,4,.geometry,3771354515,41682539⟩,
  ⟨325,326,4,.geometry,3676181189,38310105⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 54931569060 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3460456742,34124190⟩,
  ⟨327,328,3,.geometry,3249214187,30406456⟩,
  ⟨328,330,3,.geometry,3294823267,29259364⟩,
  ⟨330,331,3,.geometry,3326597508,27976900⟩,
  ⟨331,332,3,.geometry,3238323515,25783818⟩,
  ⟨332,334,3,.geometry,3691639647,27868760⟩,
  ⟨334,335,3,.geometry,3434374737,24562693⟩,
  ⟨335,336,1,.geometry,3337365149,22608817⟩,
  ⟨336,340,1,.geometry,3240735974,20785654⟩,
  ⟨340,341,1,.geometry,3691444977,22447933⟩,
  ⟨341,345,1,.geometry,3536334519,20363243⟩,
  ⟨345,349,1,.geometry,3179667140,17316074⟩,
  ⟨349,352,1,.geometry,3446489466,17782335⟩,
  ⟨352,384,1,.geometry,3497032866,17087629⟩,
  ⟨384,389,1,.geometry,3201852899,14758684⟩,
  ⟨389,394,1,.geometry,3531855843,15429104⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54726770090 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3586047096,14779451⟩,
  ⟨398,402,1,.geometry,3603965514,14035723⟩,
  ⟨402,407,0,.geometry,3547848070,13053688⟩,
  ⟨407,411,0,.geometry,3283359120,11465449⟩,
  ⟨411,418,0,.geometry,3510280197,11600437⟩,
  ⟨418,452,0,.geometry,3339275031,10464670⟩,
  ⟨452,458,0,.geometry,3691753135,10944061⟩,
  ⟨458,463,0,.geometry,3338210753,9362415⟩,
  ⟨463,470,0,.geometry,3416612405,9069958⟩,
  ⟨470,475,0,.geometry,3846998785,9650755⟩,
  ⟨475,482,0,.geometry,3470757105,8231890⟩,
  ⟨482,516,0,.geometry,3539832919,7930194⟩,
  ⟨516,522,0,.geometry,3460969110,7332066⟩,
  ⟨522,528,0,.geometry,3499842570,7006572⟩,
  ⟨528,533,0,.geometry,3864023322,7296826⟩,
  ⟨533,540,0,.geometry,3408448171,6074490⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56566521948 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3502614139,5892647⟩,
  ⟨546,581,13,.geometry,3672192849,5844338⟩,
  ⟨581,589,13,.geometry,3675982331,5540140⟩,
  ⟨589,596,13,.geometry,3597350940,5131495⟩,
  ⟨596,604,13,.geometry,3738326262,5046329⟩,
  ⟨604,611,13,.geometry,3684144585,4709835⟩,
  ⟨611,647,13,.geometry,3544223279,4282178⟩,
  ⟨647,654,13,.geometry,3619237217,4136617⟩,
  ⟨654,662,13,.geometry,3573455139,3863503⟩,
  ⟨662,674,13,.geometry,3807985693,3889239⟩,
  ⟨674,716,13,.geometry,3678574545,3547771⟩,
  ⟨716,728,13,.geometry,3783646457,3444423⟩,
  ⟨728,769,13,.geometry,3731442417,3207623⟩,
  ⟨769,782,13,.geometry,3696840753,2996801⟩,
  ⟨782,795,13,.geometry,3875369050,2963044⟩,
  ⟨795,837,13,.geometry,3776449798,2723237⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 59025054674 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,13,.geometry,3814563069,2591949⟩,
  ⟨852,866,13,.geometry,3845355966,2460032⟩,
  ⟨866,910,13,.geometry,3854546567,2321384⟩,
  ⟨910,924,13,.geometry,3867945637,2192035⟩,
  ⟨924,968,13,.geometry,4024911710,2145943⟩,
  ⟨968,981,13,.geometry,3979809140,1994043⟩,
  ⟨981,1024,13,.geometry,4071996787,1916426⟩,
  ⟨1024,1037,13,.geometry,3976197907,1758458⟩,
  ⟨1037,1051,13,.geometry,4218191640,1749935⟩,
  ⟨1051,1097,13,.geometry,4085619218,1590247⟩,
  ⟨1097,1104,13,.geometry,949657713,355004⟩,
  ⟨1104,1155,13,.off,3154126792,0⟩,
  ⟨1155,1182,12,.off,4278658756,0⟩,
  ⟨1182,1238,12,.off,4260189633,0⟩,
  ⟨1238,1291,12,.off,4312696999,0⟩,
  ⟨1291,1345,12,.off,4263367702,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 60978910692 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,12,.off,4421770934,0⟩,
  ⟨1372,1377,12,.off,4352554718,0⟩,
  ⟨1377,1410,12,.off,4355963497,0⟩,
  ⟨1410,1415,12,.off,4495663899,0⟩,
  ⟨1415,1420,12,.off,4418635529,0⟩,
  ⟨1420,1425,12,.off,4576063083,0⟩,
  ⟨1425,1429,12,.off,4511285882,0⟩,
  ⟨1429,1433,12,.off,4544077563,0⟩,
  ⟨1433,1439,12,.off,4740146642,0⟩,
  ⟨1439,1443,12,.off,4804055452,0⟩,
  ⟨1443,1474,12,.off,2903499616,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 343506 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 343506 48123716815 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148304106321 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67907095024) (y := 80397011297) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234687148069 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86383041748) (y := 148304106321) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117514403992 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60852596305) (y := 56661807687) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178858380291 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61343976299) (y := 117514403992) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413545528360 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234687148069) (y := 178858380291) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 109658339150 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 54931569060) (y := 54726770090) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 164921343292 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 55263004142) (y := 109658339150) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 115591576622 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56566521948) (y := 59025054674) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_343506 (atoms : Atoms) : Ideal.Paid params 98458 343506 109102627507 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 343506)
    (x := 60978910692) (y := 48123716815) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_343506 (atoms : Atoms) : Ideal.Paid params 20670 343506 224694204129 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 343506)
    (x := 115591576622) (y := 109102627507) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_343506 atoms)

private theorem M1996_343506 (atoms : Atoms) : Ideal.Paid params 1996 343506 389615547421 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 343506)
    (x := 164921343292) (y := 224694204129) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_343506 atoms)

private theorem M29_343506 (atoms : Atoms) : Ideal.Paid params 29 343506 803161075781 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 343506)
    (x := 413545528360) (y := 389615547421) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_343506 atoms)

private theorem budget : ticks 196779977755 ≤ params.sharpMainLo - ticks 803161075781 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 196779977755 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 803161075781) (amount := 196779977755)
    valid logRange (M29_343506 atoms) budget

end Ideal.G368
