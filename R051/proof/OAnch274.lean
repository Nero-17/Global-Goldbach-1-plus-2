import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G274 and Blocks.VerifiedGroups.V274. -/
namespace Ideal.G274

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1543613718198929,1560593469099117,29,207731⟩
def heads : Array DesignQuote := #[
  ⟨1,4,11518083343497743299,3843251748992638854,6501587663567888794176203⟩,
  ⟨1,5,22314732994891981850,6087670421304612987,6039465011010367286747012⟩,
  ⟨2,5,28721099547693239251,6884565140912010545,5927918163841310371160656⟩,
  ⟨2,6,52338425094080276057,10816711000240601183,5578338312445426644635556⟩,
  ⟨2,7,84409013841105709587,15870435741041945187,5297479286537622625034195⟩,
  ⟨2,8,126345225261029127098,22139447854869415328,5089415443360274579565488⟩,
  ⟨3,8,190622466553243154461,28870143843697661489,5021796203348837344887124⟩,
  ⟨4,8,282082535702094340626,37238379005819647444,5005687402029442288422238⟩,
  ⟨5,8,382707564014517310540,45345453091583915605,5000933985246669976678502⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17913473104,654053588⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16723103226,574835390⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13945673090,410489449⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,7,.progression 5,12555910897,339203823⟩,
  ⟨22,24,7,.progression 5,11960185228,310897608⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 5,10924163882,264901386⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86576890671 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9669031250,213138584⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8673626606,176078776⟩,
  ⟨35,66,7,.progression 4,8388395956,166240796⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 3,7629748537,140497440⟩,
  ⟨70,72,7,.progression 3,7194837392,126630034⟩,
  ⟨72,75,7,.progression 3,6997651355,120645371⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 2,6462876355,105098437⟩,
  ⟨79,80,7,.progression 2,6150800854,96096420⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 2,5733020895,84707133⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68129122191 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5259329564,72630071⟩,
  ⟨84,85,7,.progression 1,10005642536,133019294⟩,
  ⟨85,86,7,.progression 1,9450662684,120445745⟩,
  ⟨86,87,7,.progression 1,4516447245,55727429⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,6,.progression 0,7915379810,88580963⟩,
  ⟨90,91,6,.progression 0,3726476887,39837734⟩,
  ⟨91,92,6,.progression 0,3672191570,38825721⟩,
  ⟨92,93,6,.progression 0,6809090072,68201192⟩,
  ⟨93,94,6,.progression 0,3253346026,31588577⟩,
  ⟨94,95,6,.progression 0,3134509609,29699593⟩,
  ⟨95,96,6,.progression 0,6013073397,55493083⟩,
  ⟨96,97,6,.progression 12,5679969598,50185999⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10495457034,87361909⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80803173342 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2426193955,19089019⟩,
  ⟨129,130,6,.progression 12,6792861269,51027455⟩,
  ⟨130,131,6,.progression 12,6472592780,47147174⟩,
  ⟨131,132,6,.progression 12,2044265214,14414521⟩,
  ⟨132,133,6,.progression 12,3949687110,27311643⟩,
  ⟨133,134,6,.progression 12,5660643292,38197661⟩,
  ⟨134,135,6,.progression 12,3646018215,24176679⟩,
  ⟨135,136,6,.progression 12,1755433961,11432446⟩,
  ⟨136,137,6,.progression 12,6604450012,41909209⟩,
  ⟨137,138,6,.progression 11,1558229363,9618394⟩,
  ⟨138,139,6,.progression 11,4497706132,27088258⟩,
  ⟨139,140,6,.progression 11,4310424869,25297033⟩,
  ⟨140,141,6,.progression 11,4103082196,23408870⟩,
  ⟨141,142,6,.progression 11,3928030060,21891660⟩,
  ⟨142,143,6,.progression 11,3738500047,20329510⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61890458007 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4761153358,25356306⟩,
  ⟨144,145,6,.progression 11,5664000028,29559331⟩,
  ⟨145,146,6,.progression 11,3220392507,16484870⟩,
  ⟨146,147,6,.progression 11,3109619700,15745744⟩,
  ⟨147,148,6,.progression 11,2969760939,14852715⟩,
  ⟨148,149,6,.progression 11,2829437681,14003700⟩,
  ⟨149,150,6,.progression 11,4530320562,22272200⟩,
  ⟨150,151,6,.progression 11,5180848889,25329771⟩,
  ⟨151,152,5,.progression 10,4100500820,19925037⟩,
  ⟨152,153,5,.progression 10,3937447025,18839721⟩,
  ⟨153,154,5,.progression 10,3001834435,14133635⟩,
  ⟨154,155,5,.progression 10,4288620306,19915672⟩,
  ⟨155,156,5,.progression 10,2749395314,12650435⟩,
  ⟨156,157,5,.progression 10,4562043674,20788023⟩,
  ⟨157,158,5,.progression 10,3121989057,14148809⟩,
  ⟨158,159,5,.progression 10,3598734720,16257736⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61926362720 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3428487604,15469935⟩,
  ⟨160,161,5,.progression 10,3817706972,17252142⟩,
  ⟨161,162,5,.progression 10,4683291253,21251949⟩,
  ⟨162,163,5,.progression 10,3969178395,18137135⟩,
  ⟨163,192,5,.progression 10,2853270111,13148836⟩,
  ⟨192,193,5,.progression 10,3629188409,16925183⟩,
  ⟨193,194,5,.progression 10,3474733921,16421744⟩,
  ⟨194,195,5,.progression 10,3767794262,18037913⟩,
  ⟨195,196,5,.progression 10,2384749808,11657448⟩,
  ⟨196,197,5,.progression 10,5305224985,26502647⟩,
  ⟨197,198,5,.progression 10,3259122692,16657365⟩,
  ⟨198,199,5,.progression 10,4510462357,23599096⟩,
  ⟨199,200,5,.progression 10,3306131572,17798110⟩,
  ⟨200,201,5,.progression 10,3175348778,17535189⟩,
  ⟨201,202,5,.progression 10,3339982551,19004249⟩,
  ⟨202,256,5,.progression 10,3201871112,18768168⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 58394711891 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4182979549,25306105⟩,
  ⟨257,258,5,.progression 10,2949125486,18388617⟩,
  ⟨258,260,5,.progression 10,3839054676,24840437⟩,
  ⟨260,261,4,.progression 10,4164365122,27944058⟩,
  ⟨261,262,4,.progression 10,3048776363,21237755⟩,
  ⟨262,264,4,.progression 10,3138294915,22749777⟩,
  ⟨264,265,4,.progression 10,4944017268,37223321⟩,
  ⟨265,266,4,.progression 10,3080450027,24191133⟩,
  ⟨266,267,4,.progression 10,3540407351,28956750⟩,
  ⟨267,269,4,.progression 10,2823588280,24087182⟩,
  ⟨269,270,4,.progression 10,3799893034,33687628⟩,
  ⟨270,271,4,.progression 10,3805856681,35273252⟩,
  ⟨271,273,4,.progression 10,3658951310,35275282⟩,
  ⟨273,274,3,.progression 10,3818575099,38504865⟩,
  ⟨274,275,3,.progression 10,3501662878,36938815⟩,
  ⟨275,277,3,.progression 10,3502345512,38598761⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 58271547289 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 10,3489246801,40281981⟩,
  ⟨278,279,3,.progression 10,3476736025,41982836⟩,
  ⟨279,281,3,.progression 9,3834856923,48494025⟩,
  ⟨281,282,3,.progression 9,3190979957,42028806⟩,
  ⟨282,283,3,.progression 9,3760306641,51755161⟩,
  ⟨283,284,3,.progression 9,3496680473,50185404⟩,
  ⟨284,286,3,.progression 9,3577062306,53493180⟩,
  ⟨286,287,2,.geometry,3936905113,58420263⟩,
  ⟨287,288,2,.geometry,3365528719,47263496⟩,
  ⟨288,290,2,.geometry,3793461189,50560388⟩,
  ⟨290,291,2,.geometry,2998957022,37925176⟩,
  ⟨291,320,2,.geometry,4003172585,47968244⟩,
  ⟨320,322,2,.geometry,3330206163,37742025⟩,
  ⟨322,323,1,.geometry,3354522110,36091158⟩,
  ⟨323,325,1,.geometry,3975560923,40517343⟩,
  ⟨325,326,1,.geometry,3870185145,37239182⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 58176316763 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3638642356,33170281⟩,
  ⟨327,328,1,.geometry,3421685679,29556472⟩,
  ⟨328,330,1,.geometry,3475182102,28441446⟩,
  ⟨330,331,1,.geometry,3514654043,27194833⟩,
  ⟨331,332,1,.geometry,3427454185,25063057⟩,
  ⟨332,334,1,.geometry,3914228693,27089717⟩,
  ⟨334,335,1,.geometry,3648288019,23876068⟩,
  ⟨335,336,1,.geometry,3554143444,21976810⟩,
  ⟨336,340,0,.geometry,3461130258,20204613⟩,
  ⟨340,341,0,.geometry,3941088127,21820425⟩,
  ⟨341,345,0,.geometry,3774065943,19794010⟩,
  ⟨345,349,0,.geometry,3392069784,16832022⟩,
  ⟨349,352,0,.geometry,3675251236,17285250⟩,
  ⟨352,384,0,.geometry,3727605731,16609964⟩,
  ⟨384,389,0,.geometry,3411400119,14346122⟩,
  ⟨389,394,0,.geometry,3761366239,14997802⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 58096514850 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3817225891,14366310⟩,
  ⟨398,402,0,.geometry,3834437188,13643372⟩,
  ⟨402,407,0,.geometry,3776996513,12688790⟩,
  ⟨407,411,0,.geometry,3505336487,11144948⟩,
  ⟨411,418,0,.geometry,3759192463,11276163⟩,
  ⟨418,452,0,.geometry,3587071298,10172146⟩,
  ⟨452,458,0,.geometry,3978898376,10638136⟩,
  ⟨458,463,12,.geometry,3603175419,9100704⟩,
  ⟨463,470,12,.geometry,3684165847,8816423⟩,
  ⟨470,475,12,.geometry,4143905990,9380985⟩,
  ⟨475,482,12,.geometry,3734612123,8001782⟩,
  ⟨482,516,12,.geometry,3804648293,7708520⟩,
  ⟨516,522,12,.geometry,3715652872,7127113⟩,
  ⟨522,528,12,.geometry,3752932090,6810718⟩,
  ⟨528,533,12,.geometry,4138230181,7092860⟩,
  ⟨533,540,12,.geometry,3645639703,5904692⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 60635994396 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3741440871,5727933⟩,
  ⟨546,581,12,.geometry,3929818212,5680976⟩,
  ⟨581,589,12,.geometry,3946232118,5385282⟩,
  ⟨589,596,12,.geometry,3874471341,4988060⟩,
  ⟨596,604,12,.geometry,4039964665,4905276⟩,
  ⟨604,611,12,.geometry,3995139686,4578189⟩,
  ⟨611,647,12,.geometry,3857578516,4162487⟩,
  ⟨647,654,12,.geometry,3953924310,4020996⟩,
  ⟨654,662,12,.geometry,3918895278,3755517⟩,
  ⟨662,674,12,.geometry,4192966067,3780535⟩,
  ⟨674,716,12,.geometry,4067378442,3448612⟩,
  ⟨716,728,12,.geometry,4201585548,3348155⟩,
  ⟨728,769,12,.geometry,4161775072,3117974⟩,
  ⟨769,782,12,.geometry,4142098058,2913046⟩,
  ⟨782,795,12,.geometry,4362419572,2880235⟩,
  ⟨795,837,12,.geometry,4271355654,2647132⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 64722383815 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,4335778432,2519514⟩,
  ⟨852,866,11,.geometry,4385159939,2391286⟩,
  ⟨866,910,11,.geometry,4386281251,2256515⟩,
  ⟨910,915,11,.geometry,1631898964,805589⟩,
  ⟨915,924,11,.off,2758995903,0⟩,
  ⟨924,968,11,.off,4559855897,0⟩,
  ⟨968,981,11,.off,4498249065,0⟩,
  ⟨981,1024,11,.off,4591436528,0⟩,
  ⟨1024,1037,11,.off,4472572687,0⟩,
  ⟨1037,1051,11,.off,4732789694,0⟩,
  ⟨1051,1097,11,.off,4572321870,0⟩,
  ⟨1097,1155,11,.off,4581340119,0⟩,
  ⟨1155,1182,11,.off,4780816044,0⟩,
  ⟨1182,1238,11,.off,4782077055,0⟩,
  ⟨1238,1291,11,.off,4863760545,0⟩,
  ⟨1291,1345,11,.off,4831585846,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 68772892743 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1354,11,.off,1539578746,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 207731 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 207731 1539578746 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148932295533 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68129122191) (y := 80803173342) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235509186204 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86576890671) (y := 148932295533) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 120321074611 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61926362720) (y := 58394711891) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 182211532618 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61890458007) (y := 120321074611) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 417720718822 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235509186204) (y := 182211532618) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 116272831613 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 58176316763) (y := 58096514850) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 174544378902 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 58271547289) (y := 116272831613) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 125358378211 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 60635994396) (y := 64722383815) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_207731 (atoms : Atoms) : Ideal.Paid params 98458 207731 70312471489 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 207731)
    (x := 68772892743) (y := 1539578746) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_207731 (atoms : Atoms) : Ideal.Paid params 20670 207731 195670849700 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 207731)
    (x := 125358378211) (y := 70312471489) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_207731 atoms)

private theorem M1996_207731 (atoms : Atoms) : Ideal.Paid params 1996 207731 370215228602 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 207731)
    (x := 174544378902) (y := 195670849700) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_207731 atoms)

private theorem M29_207731 (atoms : Atoms) : Ideal.Paid params 29 207731 787935947424 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 207731)
    (x := 417720718822) (y := 370215228602) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_207731 atoms)

private theorem budget : ticks 211966438876 ≤ params.sharpMainLo - ticks 787935947424 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 211966438876 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 787935947424) (amount := 211966438876)
    valid logRange (M29_207731 atoms) budget

end Ideal.G274
