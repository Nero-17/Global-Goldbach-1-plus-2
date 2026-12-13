import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G323 and Blocks.VerifiedGroups.V323. -/
namespace Ideal.G323

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2717531361461299,2750141737798834,29,271906⟩
def heads : Array DesignQuote := #[
  ⟨1,4,8680846380980257515,2896548897924384768,6501587574401717245641603⟩,
  ⟨1,5,16817969373319210328,4588103044350042539,6039464928181987343377862⟩,
  ⟨2,5,21646263721526319124,5188699797462972714,5927918082542742194555579⟩,
  ⟨2,6,39445960505521230867,8152245643321632129,5578338235941179272800034⟩,
  ⟨2,7,63616637204710717149,11961093406734012099,5297479213885222737372501⟩,
  ⟨2,8,95222748096328468959,16685868497031214526,5089415373561370990624445⟩,
  ⟨3,8,143666655786603377074,21758601516359081283,5021796134477299357524790⟩,
  ⟨4,8,212597480704962304798,28065500964923659228,5005687333378828822301876⟩,
  ⟨5,8,288435673558075299665,34175570781366695278,5000933916661247352891835⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17900418770,647206325⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16709967942,568040055⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13932324396,403493412⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12543553445,332091419⟩,
  ⟨22,24,8,.progression 5,11948378080,303731493⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10913311871,257635113⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86460152321 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 5,9658510584,207311774⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8663002062,170838808⟩,
  ⟨35,66,7,.progression 4,8377738299,160973739⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7619000580,136224719⟩,
  ⟨70,72,7,.progression 4,7184034452,123075448⟩,
  ⟨72,75,7,.progression 3,6986821080,117085427⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6451970455,101595804⟩,
  ⟨79,80,7,.progression 3,6139847684,93141557⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5722000130,82447931⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67995620533 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 2,5248227000,70546979⟩,
  ⟨84,85,7,.progression 2,9983342025,129063110⟩,
  ⟨85,86,7,.progression 1,9428254626,116550805⟩,
  ⟨86,87,7,.progression 1,4505200341,53766163⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7893819442,85479889⟩,
  ⟨90,91,7,.progression 1,3716434009,38616084⟩,
  ⟨91,92,7,.progression 0,3662321697,37610949⟩,
  ⟨92,93,7,.progression 0,6791056432,65742602⟩,
  ⟨93,94,7,.progression 0,3244810888,30350533⟩,
  ⟨94,95,6,.progression 0,3126213618,28454352⟩,
  ⟨95,96,6,.progression 0,5996419908,52986452⟩,
  ⟨96,97,6,.progression 0,5663233205,48117168⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 0,10461750659,84492882⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80562861818 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2417709733,18375352⟩,
  ⟨129,130,6,.progression 12,6767257257,48862803⟩,
  ⟨130,131,6,.progression 12,6446882635,44965981⟩,
  ⟨131,132,6,.progression 12,2035655657,13681294⟩,
  ⟨132,133,6,.progression 12,3932416838,25837241⟩,
  ⟨133,134,6,.progression 12,5634637274,35970375⟩,
  ⟨134,135,6,.progression 12,3628630064,22683921⟩,
  ⟨135,136,6,.progression 12,1746712065,10681736⟩,
  ⟨136,137,6,.progression 12,6569382152,38878175⟩,
  ⟨137,138,6,.progression 12,1549419848,8912938⟩,
  ⟨138,139,6,.progression 12,4471191977,25280121⟩,
  ⟨139,140,6,.progression 12,4283816366,23802599⟩,
  ⟨140,141,6,.progression 11,4076364448,22103755⟩,
  ⟨141,142,6,.progression 11,3901215430,20577466⟩,
  ⟨142,143,6,.progression 11,3711575580,19005012⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61552486093 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4725117915,23577539⟩,
  ⟨144,145,6,.progression 11,5618772007,27318631⟩,
  ⟨145,146,6,.progression 11,3193135916,15129200⟩,
  ⟨146,147,6,.progression 11,3082284467,14382707⟩,
  ⟨147,148,6,.progression 11,2942322696,13480007⟩,
  ⟨148,149,6,.progression 11,2801890836,12620794⟩,
  ⟨149,150,6,.progression 11,4484258790,19953246⟩,
  ⟨150,151,6,.progression 11,5125358081,22526669⟩,
  ⟨151,152,6,.progression 11,4055240667,17641938⟩,
  ⟨152,153,6,.progression 11,3894351409,16842537⟩,
  ⟨153,154,6,.progression 11,2969324198,12784300⟩,
  ⟨154,155,6,.progression 10,4242697299,18101965⟩,
  ⟨155,156,6,.progression 10,2720235853,11433976⟩,
  ⟨156,157,6,.progression 10,4514324789,18641747⟩,
  ⟨157,158,5,.progression 10,3088042555,12605683⟩,
  ⟨158,159,5,.progression 10,3557859797,14394617⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61286652831 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3387444732,13593081⟩,
  ⟨160,161,5,.progression 10,3769634534,15047018⟩,
  ⟨161,162,5,.progression 10,4621238411,18396716⟩,
  ⟨162,163,5,.progression 10,3913798202,15580982⟩,
  ⟨163,192,5,.progression 10,2811586271,11219560⟩,
  ⟨192,193,5,.progression 10,3573388936,14334733⟩,
  ⟨193,194,5,.progression 10,3418729782,13814552⟩,
  ⟨194,195,5,.progression 10,3704594224,15088844⟩,
  ⟨195,196,5,.progression 10,2342431912,9676297⟩,
  ⟨196,197,5,.progression 10,5206086082,21847453⟩,
  ⟨197,198,5,.progression 10,3195146551,13644770⟩,
  ⟨198,199,5,.progression 10,4417718650,19220257⟩,
  ⟨199,200,5,.progression 10,3234499538,14405971⟩,
  ⟨200,201,5,.progression 10,3103472179,14123032⟩,
  ⟨201,202,5,.progression 10,3260618664,15226345⟩,
  ⟨202,256,5,.progression 10,3122222912,14966988⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 57322798179 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4073972834,20090290⟩,
  ⟨257,258,5,.progression 10,2868919346,14541754⟩,
  ⟨258,260,5,.progression 10,3729249092,19559203⟩,
  ⟨260,261,5,.progression 10,4043818092,21921329⟩,
  ⟨261,262,5,.progression 10,2962014684,16604171⟩,
  ⟨262,264,5,.progression 10,3050655476,17728379⟩,
  ⟨264,265,5,.progression 10,4808510014,28925759⟩,
  ⟨265,266,5,.progression 10,2997838558,18745320⟩,
  ⟨266,267,4,.progression 10,3446611632,22382574⟩,
  ⟨267,269,4,.progression 10,2745132579,18575262⟩,
  ⟨269,270,4,.progression 10,3689684071,25928545⟩,
  ⟨270,271,4,.progression 10,3689954756,27093836⟩,
  ⟨271,273,4,.progression 10,3542656990,27051019⟩,
  ⟨273,274,4,.progression 10,3693167849,29478110⟩,
  ⟨274,275,4,.progression 10,3389616296,28237858⟩,
  ⟨275,277,4,.progression 10,3393249976,29468787⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 56491384441 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3383823701,30715701⟩,
  ⟨278,279,4,.progression 10,3374965230,31977745⟩,
  ⟨279,281,4,.progression 10,3726588002,36954168⟩,
  ⟨281,282,3,.progression 10,3098252549,32082955⟩,
  ⟨282,283,3,.progression 10,3645754192,39574075⟩,
  ⟨283,284,3,.progression 9,3385316004,38366679⟩,
  ⟨284,286,3,.progression 9,3458104802,40843476⟩,
  ⟨286,287,3,.progression 9,3807522784,47058014⟩,
  ⟨287,288,3,.progression 9,3259308934,42148038⟩,
  ⟨288,290,3,.progression 9,3678603810,49654064⟩,
  ⟨290,291,3,.geometry,2912167404,38539398⟩,
  ⟨291,320,3,.geometry,3893017040,48745119⟩,
  ⟨320,322,2,.geometry,3240954038,38353280⟩,
  ⟨322,323,2,.geometry,3261650981,36675676⟩,
  ⟨323,325,2,.geometry,3863658518,41173546⟩,
  ⟨325,326,2,.geometry,3759273349,37842293⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 56379665565 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3532553225,33707494⟩,
  ⟨327,328,2,.geometry,3320158869,30035157⟩,
  ⟨328,330,2,.geometry,3370209349,28902072⟩,
  ⟨330,331,1,.geometry,3403601787,27635269⟩,
  ⟨331,332,1,.geometry,3314022731,25468968⟩,
  ⟨332,334,1,.geometry,3778787859,27528450⟩,
  ⟨334,335,1,.geometry,3516286095,24262754⟩,
  ⟨335,336,1,.geometry,3419672877,22332737⟩,
  ⟨336,340,1,.geometry,3324566759,20531838⟩,
  ⟨340,341,1,.geometry,3791430235,22173818⟩,
  ⟨341,345,1,.geometry,3636686776,20114584⟩,
  ⟨345,349,1,.geometry,3274251020,17104625⟩,
  ⟨349,352,1,.geometry,3553738601,17565193⟩,
  ⟨352,384,1,.geometry,3610850112,16878970⟩,
  ⟨384,389,0,.geometry,3304255799,14578464⟩,
  ⟨389,394,0,.geometry,3637947251,15240698⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 56153080436 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3685964694,14598978⟩,
  ⟨398,402,0,.geometry,3696526225,13864331⟩,
  ⟨402,407,0,.geometry,3634852574,12894289⟩,
  ⟨407,411,0,.geometry,3367640865,11325444⟩,
  ⟨411,418,0,.geometry,3604788752,11458784⟩,
  ⟨418,452,0,.geometry,3433359857,10336886⟩,
  ⟨452,458,0,.geometry,3800778223,10810423⟩,
  ⟨458,463,0,.geometry,3441474601,9248091⟩,
  ⟨463,470,0,.geometry,3527212805,8959205⟩,
  ⟨470,475,0,.geometry,3977417201,9532911⟩,
  ⟨475,482,0,.geometry,3593859667,8131371⟩,
  ⟨482,516,0,.geometry,3671207360,7833359⟩,
  ⟨516,522,12,.geometry,3594889322,7242535⟩,
  ⟨522,528,12,.geometry,3625325875,6921016⟩,
  ⟨528,533,12,.geometry,3990909057,7207726⟩,
  ⟨533,540,12,.geometry,3509898671,6000316⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 58312471414 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3595864159,5820694⟩,
  ⟨546,581,12,.geometry,3770009648,5772976⟩,
  ⟨581,589,12,.geometry,3778592450,5472492⟩,
  ⟨589,596,12,.geometry,3702569737,5068837⟩,
  ⟨596,604,12,.geometry,3852854205,4984711⟩,
  ⟨604,611,12,.geometry,3802225138,4652327⟩,
  ⟨611,647,12,.geometry,3663199943,4229892⟩,
  ⟨647,654,12,.geometry,3746313293,4086109⟩,
  ⟨654,662,12,.geometry,3704613998,3816330⟩,
  ⟨662,674,12,.geometry,3954157435,3841752⟩,
  ⟨674,716,12,.geometry,3826198026,3504453⟩,
  ⟨716,728,12,.geometry,3942332169,3402368⟩,
  ⟨728,769,12,.geometry,3894833794,3168459⟩,
  ⟨769,782,12,.geometry,3865898814,2960212⟩,
  ⟨782,795,12,.geometry,4060295420,2926868⟩,
  ⟨795,837,12,.geometry,3964358730,2689990⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 61190715429 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,4012461359,2560305⟩,
  ⟨852,866,12,.geometry,4053315059,2429999⟩,
  ⟨866,910,12,.geometry,4071691257,2293044⟩,
  ⟨910,924,12,.geometry,4094805817,2165275⟩,
  ⟨924,968,12,.geometry,4270521455,2119747⟩,
  ⟨968,981,12,.geometry,4232453927,1969702⟩,
  ⟨981,1024,12,.geometry,4340757278,1893034⟩,
  ⟨1024,1027,11,.geometry,960878121,403556⟩,
  ⟨1027,1037,11,.off,3262405481,0⟩,
  ⟨1037,1051,11,.off,4458839482,0⟩,
  ⟨1051,1097,11,.off,4296909977,0⟩,
  ⟨1097,1155,11,.off,4294340523,0⟩,
  ⟨1155,1182,11,.off,4469320960,0⟩,
  ⟨1182,1238,11,.off,4458343097,0⟩,
  ⟨1238,1291,11,.off,4521928235,0⟩,
  ⟨1291,1345,11,.off,4479112302,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 64293918992 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4655047763,0⟩,
  ⟨1372,1377,11,.off,4591925572,0⟩,
  ⟨1377,1410,11,.off,4605314856,0⟩,
  ⟨1410,1415,11,.off,4763686868,0⟩,
  ⟨1415,1420,11,.off,4692630133,0⟩,
  ⟨1420,1423,11,.off,4024264789,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 271906 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 271906 27332869981 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148558482351 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67995620533) (y := 80562861818) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235018634672 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86460152321) (y := 148558482351) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 118609451010 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61286652831) (y := 57322798179) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 180161937103 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61552486093) (y := 118609451010) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 415180571775 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235018634672) (y := 180161937103) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 112532746001 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 56379665565) (y := 56153080436) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 169024130442 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 56491384441) (y := 112532746001) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 119503186843 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 58312471414) (y := 61190715429) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_271906 (atoms : Atoms) : Ideal.Paid params 98458 271906 91626788973 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 271906)
    (x := 64293918992) (y := 27332869981) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_271906 (atoms : Atoms) : Ideal.Paid params 20670 271906 211129975816 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 271906)
    (x := 119503186843) (y := 91626788973) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_271906 atoms)

private theorem M1996_271906 (atoms : Atoms) : Ideal.Paid params 1996 271906 380154106258 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 271906)
    (x := 169024130442) (y := 211129975816) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_271906 atoms)

private theorem M29_271906 (atoms : Atoms) : Ideal.Paid params 29 271906 795334678033 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 271906)
    (x := 415180571775) (y := 380154106258) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_271906 atoms)

private theorem budget : ticks 204591675764 ≤ params.sharpMainLo - ticks 795334678033 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 204591675764 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 795334678033) (amount := 204591675764)
    valid logRange (M29_271906 atoms) budget

end Ideal.G323
