import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G529 and Blocks.VerifiedGroups.V529. -/
namespace Ideal.G529

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨17000000000000000,17816000000000000,41,845623⟩
def heads : Array DesignQuote := #[
  ⟨1,4,3829803848891263647,1277896437867668492,7174165418663212142745870⟩,
  ⟨1,5,7419728833742831485,2024174541346818726,6664236994297444612991874⟩,
  ⟨2,5,9549870012293568268,2289145193818067574,6541150822898811071327116⟩,
  ⟨2,6,17402716884541251266,3596599275671848476,6155407553604879168431314⟩,
  ⟨2,7,28066303781918816539,5276982780584451925,5845494157761891143882549⟩,
  ⟨2,8,42010244992280197902,7361454153376828142,5615906477669310073472149⟩,
  ⟨2,9,59708818288478985723,9872824805945415911,5450930474051869778005668⟩,
  ⟨2,10,80853787661292104971,12789499172742141356,5308256702742813616607525⟩,
  ⟨2,11,106071500175204710534,16140028861582197841,5198153762704216830323222⟩,
  ⟨3,11,172937645228750884238,22818496014872471323,5065473447980178822263422⟩,
  ⟨4,11,290325280342584644835,33126512382016133721,5026326713898055050948488⟩,
  ⟨5,11,472389537727227103688,47285232772769974138,5009841364111888923433758⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨21,22,11,.progression 8,12588963084,339405335⟩,
  ⟨22,24,11,.progression 8,11992795438,310431576⟩,
  ⟨24,25,12,.geometry,0,0⟩,
  ⟨25,27,11,.progression 8,10956009259,263333747⟩,
  ⟨27,28,12,.geometry,0,0⟩,
  ⟨28,29,12,.geometry,0,0⟩,
  ⟨29,31,11,.progression 7,9699962703,210751083⟩,
  ⟨31,32,12,.geometry,0,0⟩,
  ⟨32,33,12,.geometry,0,0⟩,
  ⟨33,35,11,.progression 6,8703845466,173243904⟩,
  ⟨35,66,11,.progression 6,8418414278,163076205⟩,
  ⟨66,67,12,.geometry,0,0⟩,
  ⟨67,70,11,.progression 5,7659235907,137430798⟩,
  ⟨70,72,10,.progression 5,7223418639,123428356⟩,
  ⟨72,75,10,.progression 5,7025406858,117383108⟩,
  ⟨75,76,12,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 78 41 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 41 78 86106535744 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨76,79,10,.progression 5,6488391719,101775515⟩,
  ⟨79,80,10,.progression 5,6175007495,93255790⟩,
  ⟨80,81,12,.geometry,0,0⟩,
  ⟨81,82,10,.progression 4,5755473523,82153992⟩,
  ⟨82,83,12,.geometry,0,0⟩,
  ⟨83,84,10,.progression 4,5279791041,70384213⟩,
  ⟨84,85,10,.progression 4,10044405877,128908140⟩,
  ⟨85,86,10,.progression 4,9487087735,116724179⟩,
  ⟨86,87,10,.progression 3,4533778567,53808282⟩,
  ⟨87,88,12,.geometry,0,0⟩,
  ⟨88,89,12,.geometry,0,0⟩,
  ⟨89,90,10,.progression 3,7946507319,85082646⟩,
  ⟨90,91,10,.progression 3,3741858048,38325152⟩,
  ⟨91,92,10,.progression 2,3687530479,37306743⟩,
  ⟨92,93,10,.progression 2,6839350327,65057331⟩,
  ⟨93,94,10,.progression 2,3268359545,29986783⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 159 78 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 78 159 74150310441 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨94,95,10,.progression 1,3149432241,28058741⟩,
  ⟨95,96,10,.progression 1,6042724344,52080990⟩,
  ⟨96,97,10,.progression 1,5709369348,47068052⟩,
  ⟨97,98,12,.geometry,0,0⟩,
  ⟨98,99,10,.progression 1,10553615582,82039681⟩,
  ⟨99,128,12,.geometry,0,0⟩,
  ⟨128,129,10,.progression 0,2440589542,17946941⟩,
  ⟨129,130,10,.progression 0,6835699860,47556355⟩,
  ⟨130,131,9,.progression 0,6512784152,43644919⟩,
  ⟨131,132,9,.progression 0,2056642189,13235560⟩,
  ⟨132,133,9,.progression 0,3973188124,24938910⟩,
  ⟨133,134,9,.progression 0,5693510472,34609441⟩,
  ⟨134,135,9,.progression 0,3666773582,21769910⟩,
  ⟨135,136,9,.progression 0,1765199250,10221069⟩,
  ⟨136,137,9,.progression 15,6639722032,36758300⟩,
  ⟨137,138,9,.progression 15,1566201802,8286048⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 337 159 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 159 337 67073667437 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨138,139,9,.progression 15,4520008266,23221507⟩,
  ⟨139,140,9,.progression 15,4331014497,21561298⟩,
  ⟨140,141,9,.progression 15,4121771632,19809861⟩,
  ⟨141,142,9,.progression 15,3945111107,18401260⟩,
  ⟨142,143,9,.progression 15,3753835303,16949516⟩,
  ⟨143,144,9,.progression 15,4779535680,20971489⟩,
  ⟨144,145,9,.progression 15,5684315070,24224601⟩,
  ⟨145,146,9,.progression 15,3230927148,13367979⟩,
  ⟨146,147,9,.progression 15,3119121191,12677396⟩,
  ⟨147,148,9,.progression 15,2977954708,11841875⟩,
  ⟨148,149,9,.progression 15,2836314731,11046045⟩,
  ⟨149,150,9,.progression 14,4540036445,17318501⟩,
  ⟨150,151,9,.progression 14,5190093376,19177115⟩,
  ⟨151,152,9,.progression 14,4107332611,14697023⟩,
  ⟨152,153,9,.progression 14,3945062479,13786226⟩,
  ⟨153,154,9,.progression 14,3008639399,10240596⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 723 337 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 337 723 64360365931 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨154,155,9,.progression 14,4299859084,14279397⟩,
  ⟨155,156,9,.progression 14,2757416696,8991193⟩,
  ⟨156,157,9,.progression 14,4577285014,14593825⟩,
  ⟨157,158,9,.progression 14,3133536096,9831589⟩,
  ⟨158,159,9,.progression 14,3613305743,11186179⟩,
  ⟨159,160,9,.progression 14,3443883635,10515871⟩,
  ⟨160,161,9,.progression 14,3836553259,11589021⟩,
  ⟨161,162,9,.progression 14,4708616791,14104235⟩,
  ⟨162,163,9,.progression 14,3992633322,11889270⟩,
  ⟨163,192,9,.progression 13,2871464173,8470932⟩,
  ⟨192,193,8,.progression 13,3651675009,10568632⟩,
  ⟨193,194,8,.progression 13,3493677605,9960713⟩,
  ⟨194,195,8,.progression 13,3785855462,10674088⟩,
  ⟨195,196,8,.progression 13,2393855749,6662903⟩,
  ⟨196,197,8,.progression 13,5320463061,14674758⟩,
  ⟨197,198,8,.progression 13,3265394722,8951906⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1565 723 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 723 1565 59322419933 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨198,199,8,.progression 13,4514913455,12335759⟩,
  ⟨199,200,8,.progression 13,3305718149,9022783⟩,
  ⟨200,201,8,.progression 13,3171850847,8670014⟩,
  ⟨201,202,8,.progression 13,3332512396,9146352⟩,
  ⟨202,256,8,.progression 13,3191112694,8812999⟩,
  ⟨256,257,8,.progression 13,4163925196,11599839⟩,
  ⟨257,258,8,.progression 13,2932304830,8251210⟩,
  ⟨258,260,7,.progression 13,3808506533,10881254⟩,
  ⟨260,261,7,.progression 13,4125403107,11985251⟩,
  ⟨261,262,7,.progression 13,3018510792,8932856⟩,
  ⟨262,264,7,.progression 13,3105187492,9387539⟩,
  ⟨264,265,7,.progression 13,4888860288,15104805⟩,
  ⟨265,266,7,.progression 13,3043945877,9649692⟩,
  ⟨266,267,7,.progression 13,3496011545,11376821⟩,
  ⟨267,269,7,.progression 13,2786100891,9328087⟩,
  ⟨269,270,6,.progression 13,3743042063,12888651⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3407 1565 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1565 3407 56795280067 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨270,271,6,.progression 13,3740494899,13322771⟩,
  ⟨271,273,6,.progression 13,3588685995,13184653⟩,
  ⟨273,274,6,.progression 13,3738113326,14236739⟩,
  ⟨274,275,6,.progression 13,3428079440,13528349⟩,
  ⟨275,277,6,.progression 13,3428945382,14017299⟩,
  ⟨277,278,5,.progression 13,3411949610,14509123⟩,
  ⟨278,279,5,.progression 13,3394879374,15012563⟩,
  ⟨279,281,5,.progression 13,3738674868,17245795⟩,
  ⟨281,282,5,.progression 13,3106302549,14898594⟩,
  ⟨282,283,5,.progression 13,3654398622,18288190⟩,
  ⟨283,284,5,.progression 13,3392579260,17684454⟩,
  ⟨284,286,5,.progression 13,3464726390,18803068⟩,
  ⟨286,287,5,.progression 13,3813809123,21637283⟩,
  ⟨287,288,5,.progression 13,3263795785,19357764⟩,
  ⟨288,290,5,.progression 13,3682671651,22782645⟩,
  ⟨290,291,4,.progression 13,2912078112,18810900⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7426 3407 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3407 7426 56027504576 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨291,320,4,.progression 13,3884194001,26253316⟩,
  ⟨320,322,4,.progression 13,3228540825,22866290⟩,
  ⟨322,323,4,.progression 13,3250614036,24053818⟩,
  ⟨323,325,4,.progression 12,3852461967,29836848⟩,
  ⟨325,326,4,.progression 12,3750390003,30405504⟩,
  ⟨326,327,4,.progression 12,3526044008,29842009⟩,
  ⟨327,328,4,.progression 12,3315822742,29290711⟩,
  ⟨328,330,4,.progression 12,3367679255,31049585⟩,
  ⟨330,331,4,.geometry,3405938319,32096783⟩,
  ⟨331,332,3,.geometry,3320452169,29580748⟩,
  ⟨332,334,3,.geometry,3782935500,31972719⟩,
  ⟨334,335,3,.geometry,3517026296,28179799⟩,
  ⟨335,336,3,.geometry,3417203012,25938194⟩,
  ⟨336,340,3,.geometry,3318901608,23846553⟩,
  ⟨340,341,3,.geometry,3781211912,25753619⟩,
  ⟨341,345,3,.geometry,3623066104,23361936⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 16198 7426 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7426 16198 56786810189 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨345,349,3,.geometry,3258347599,19866041⟩,
  ⟨349,352,3,.geometry,3532523084,20400963⟩,
  ⟨352,384,3,.geometry,3585115242,19603955⟩,
  ⟨384,389,2,.geometry,3277290886,16932049⟩,
  ⟨389,394,2,.geometry,3605764300,17701195⟩,
  ⟨394,398,2,.geometry,3650510009,16955874⟩,
  ⟨398,402,2,.geometry,3658090214,16102624⟩,
  ⟨402,407,2,.geometry,3594053401,14975975⟩,
  ⟨407,411,2,.geometry,3327076762,13153851⟩,
  ⟨411,418,1,.geometry,3557651622,13308717⟩,
  ⟨418,452,1,.geometry,3382489679,12005697⟩,
  ⟨452,458,1,.geometry,3737310489,12555682⟩,
  ⟨458,463,1,.geometry,3377329418,10741123⟩,
  ⟨463,470,1,.geometry,3454468052,10405599⟩,
  ⟨470,475,1,.geometry,3887004616,11071923⟩,
  ⟨475,482,1,.geometry,3504427054,9444116⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 35347 16198 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 16198 35347 56624677811 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨482,516,1,.geometry,3571575526,9097992⟩,
  ⟨516,522,1,.geometry,3489435842,8411783⟩,
  ⟨522,528,1,.geometry,3525917614,8038357⟩,
  ⟨528,533,1,.geometry,3889626788,8371353⟩,
  ⟨533,540,1,.geometry,3428165040,6969016⟩,
  ⟨540,546,0,.geometry,3508290597,6760394⟩,
  ⟨546,581,0,.geometry,3673694700,6704971⟩,
  ⟨581,589,0,.geometry,3677374470,6355977⟩,
  ⟨589,596,0,.geometry,3598594765,5887154⟩,
  ⟨596,604,0,.geometry,3739485855,5789446⟩,
  ⟨604,611,0,.geometry,3685148736,5403400⟩,
  ⟨611,647,0,.geometry,3545041014,4912766⟩,
  ⟨647,654,0,.geometry,3619913073,4745770⟩,
  ⟨654,662,0,.geometry,3573954734,4432437⟩,
  ⟨662,674,0,.geometry,3808323168,4461962⟩,
  ⟨674,716,0,.geometry,3678698983,4070208⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 77146 35347 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 35347 77146 58113653891 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨716,728,0,.geometry,3783552849,3951641⟩,
  ⟨728,769,0,.geometry,3731120240,3679969⟩,
  ⟨769,782,0,.geometry,3696275183,3438101⟩,
  ⟨782,795,15,.geometry,3868134665,3399373⟩,
  ⟨795,837,15,.geometry,3752399839,3124252⟩,
  ⟨837,852,15,.geometry,3772409236,2973629⟩,
  ⟨852,866,15,.geometry,3784183296,2822286⟩,
  ⟨866,910,15,.geometry,3774051929,2663220⟩,
  ⟨910,924,15,.geometry,3767394912,2514822⟩,
  ⟨924,968,15,.geometry,3899218347,2461942⟩,
  ⟨968,981,15,.geometry,3833923577,2287673⟩,
  ⟨981,1024,15,.geometry,3900080331,2198625⟩,
  ⟨1024,1037,15,.geometry,3785989374,2017395⟩,
  ⟨1037,1051,15,.geometry,3991691428,2007615⟩,
  ⟨1051,1097,15,.geometry,3842040199,1824411⟩,
  ⟨1097,1155,15,.geometry,3834907585,1718782⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 168388 77146 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 77146 168388 61060456726 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1155,1182,15,.geometry,3985892325,1684026⟩,
  ⟨1182,1238,15,.geometry,3970734197,1581869⟩,
  ⟨1238,1291,15,.geometry,4021791230,1510729⟩,
  ⟨1291,1345,15,.geometry,3977963621,1407439⟩,
  ⟨1345,1372,15,.geometry,4128075758,1375160⟩,
  ⟨1372,1377,15,.geometry,4065815074,1273904⟩,
  ⟨1377,1410,15,.geometry,4071358417,1201054⟩,
  ⟨1410,1415,15,.geometry,4204491205,1165334⟩,
  ⟨1415,1419,15,.geometry,4134962053,1077569⟩,
  ⟨1419,1420,12,.off,0,0⟩,
  ⟨1420,1425,15,.off,4284991231,0⟩,
  ⟨1425,1429,15,.off,4227031069,0⟩,
  ⟨1429,1433,15,.off,4260541939,0⟩,
  ⟨1433,1439,15,.off,4447332820,0⟩,
  ⟨1439,1443,14,.off,4505899239,0⟩,
  ⟨1443,1476,14,.off,4467116074,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 350057 168388 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 168388 350057 62766273336 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1476,1480,14,.off,4473647402,0⟩,
  ⟨1480,1485,14,.off,4445640104,0⟩,
  ⟨1485,1490,14,.off,4503148416,0⟩,
  ⟨1490,1495,14,.off,4616087485,0⟩,
  ⟨1495,1499,14,.off,4644993386,0⟩,
  ⟨1499,1539,14,.off,4585648068,0⟩,
  ⟨1539,1544,14,.off,4714516639,0⟩,
  ⟨1544,1549,14,.off,4755965820,0⟩,
  ⟨1549,1554,14,.off,4794267460,0⟩,
  ⟨1554,1600,14,.off,4799576960,0⟩,
  ⟨1600,1605,14,.off,4921447927,0⟩,
  ⟨1605,1610,14,.off,4924657684,0⟩,
  ⟨1610,1615,14,.off,4976764459,0⟩,
  ⟨1615,1666,14,.off,5077958647,0⟩,
  ⟨1666,1671,14,.off,5160491168,0⟩,
  ⟨1671,1676,14,.off,5179481692,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 764117 350057 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 350057 764117 76574293317 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1676,1729,14,.off,5320213219,0⟩,
  ⟨1729,1734,14,.off,5365107840,0⟩,
  ⟨1734,3521,14,.off,410666312,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 845623 764117 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 764117 845623 11095987371 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M78_337 (atoms : Atoms) : Ideal.Paid params 78 337 141223977878 [] :=
  Ideal.Paid.append (o := params) (a := 78) (b := 159) (c := 337)
    (x := 74150310441) (y := 67073667437) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M41_337 (atoms : Atoms) : Ideal.Paid params 41 337 227330513622 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 78) (c := 337)
    (x := 86106535744) (y := 141223977878) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M78_337 atoms)

private theorem M337_1565 (atoms : Atoms) : Ideal.Paid params 337 1565 123682785864 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 723) (c := 1565)
    (x := 64360365931) (y := 59322419933) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1565_7426 (atoms : Atoms) : Ideal.Paid params 1565 7426 112822784643 [] :=
  Ideal.Paid.append (o := params) (a := 1565) (b := 3407) (c := 7426)
    (x := 56795280067) (y := 56027504576) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M337_7426 (atoms : Atoms) : Ideal.Paid params 337 7426 236505570507 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 1565) (c := 7426)
    (x := 123682785864) (y := 112822784643) (xs := []) (ys := [])
    (by decide) (by decide) (M337_1565 atoms) (M1565_7426 atoms)

private theorem M41_7426 (atoms : Atoms) : Ideal.Paid params 41 7426 463836084129 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 337) (c := 7426)
    (x := 227330513622) (y := 236505570507) (xs := []) (ys := [])
    (by decide) (by decide) (M41_337 atoms) (M337_7426 atoms)

private theorem M16198_77146 (atoms : Atoms) : Ideal.Paid params 16198 77146 114738331702 [] :=
  Ideal.Paid.append (o := params) (a := 16198) (b := 35347) (c := 77146)
    (x := 56624677811) (y := 58113653891) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7426_77146 (atoms : Atoms) : Ideal.Paid params 7426 77146 171525141891 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 16198) (c := 77146)
    (x := 56786810189) (y := 114738331702) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M16198_77146 atoms)

private theorem M77146_350057 (atoms : Atoms) : Ideal.Paid params 77146 350057 123826730062 [] :=
  Ideal.Paid.append (o := params) (a := 77146) (b := 168388) (c := 350057)
    (x := 61060456726) (y := 62766273336) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M350057_845623 (atoms : Atoms) : Ideal.Paid params 350057 845623 87670280688 [] :=
  Ideal.Paid.append (o := params) (a := 350057) (b := 764117) (c := 845623)
    (x := 76574293317) (y := 11095987371) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M77146_845623 (atoms : Atoms) : Ideal.Paid params 77146 845623 211497010750 [] :=
  Ideal.Paid.append (o := params) (a := 77146) (b := 350057) (c := 845623)
    (x := 123826730062) (y := 87670280688) (xs := []) (ys := [])
    (by decide) (by decide) (M77146_350057 atoms) (M350057_845623 atoms)

private theorem M7426_845623 (atoms : Atoms) : Ideal.Paid params 7426 845623 383022152641 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 77146) (c := 845623)
    (x := 171525141891) (y := 211497010750) (xs := []) (ys := [])
    (by decide) (by decide) (M7426_77146 atoms) (M77146_845623 atoms)

private theorem M41_845623 (atoms : Atoms) : Ideal.Paid params 41 845623 846858236770 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 7426) (c := 845623)
    (x := 463836084129) (y := 383022152641) (xs := []) (ys := [])
    (by decide) (by decide) (M41_7426 atoms) (M7426_845623 atoms)

private theorem budget : ticks 152792083265 ≤ params.sharpMainLo - ticks 846858236770 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 152792083265 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 846858236770) (amount := 152792083265)
    valid logRange (M41_845623 atoms) budget

end Ideal.G529
