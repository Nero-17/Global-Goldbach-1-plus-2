import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G207 and Blocks.VerifiedGroups.V207. -/
namespace Ideal.G207

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨716934050000000,726254192650000,29,170509⟩
def heads : Array DesignQuote := #[
  ⟨1,4,16900916287097116189,5639343368250080373,6501587832734601628103804⟩,
  ⟨1,5,32743244642596821715,8932660689603473766,6039465168152975531988583⟩,
  ⟨1,6,56106621462872947124,13361987468996745555,5752630410826448989572238⟩,
  ⟨2,5,42143542871298781211,10101973356510970746,5927918318081548543271115⟩,
  ⟨2,6,76798126619664769294,15871754292825890576,5578338457589844319701196⟩,
  ⟨2,7,123856501457986693576,23287268800682295475,5297479424374287080251859⟩,
  ⟨2,8,185391076280987953102,32486018765177550055,5089415575783264986036973⟩,
  ⟨3,8,279707452351236027705,42362214306688689081,5021796334012422949180510⟩,
  ⟨4,8,413910191526803942615,54641230761397689542,5005687532273888275146974⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17936588692,666801754⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16745154398,587727554⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13965261040,423762389⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12575395617,352483695⟩,
  ⟨22,24,8,.progression 5,11979758491,323022664⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10943902022,275150497⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86775008813 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 4,9688991144,222569359⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 4,8693783580,183526210⟩,
  ⟨35,66,8,.progression 4,8408615751,173160824⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 3,7650139649,146792225⟩,
  ⟨70,72,8,.progression 3,7215332820,132039347⟩,
  ⟨72,75,8,.progression 3,7018198642,125671636⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,8,.progression 1,6483567118,109090255⟩,
  ⟨79,80,8,.progression 1,6171581297,99938222⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5753363653,88362149⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68364723881 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5278192550,76262809⟩,
  ⟨84,85,7,.progression 0,10041769591,140090267⟩,
  ⟨85,86,7,.progression 0,9485062419,126533465⟩,
  ⟨86,87,7,.progression 0,4532998287,58418900⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 0,7946210693,93135672⟩,
  ⟨90,91,7,.progression 0,3741975247,42136954⟩,
  ⟨91,92,7,.progression 0,3687711369,41130398⟩,
  ⟨92,93,7,.progression 12,6840338118,72255438⟩,
  ⟨93,94,7,.progression 12,3269033189,33348714⟩,
  ⟨94,95,7,.progression 12,3150248832,31258368⟩,
  ⟨95,96,7,.progression 12,6044668534,58193036⟩,
  ⟨96,97,7,.progression 12,5711722022,52825637⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 12,10559405046,92709926⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81207635481 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 12,2442290291,20442994⟩,
  ⟨129,130,7,.progression 12,6841437412,55134249⟩,
  ⟨130,131,7,.progression 12,6521370281,51285348⟩,
  ⟨131,132,7,.progression 12,2060599336,15805606⟩,
  ⟨132,133,7,.progression 12,3982452413,30108892⟩,
  ⟨133,134,7,.progression 11,5709982123,42364167⟩,
  ⟨134,135,7,.progression 11,3679007160,26686413⟩,
  ⟨135,136,7,.progression 11,1771981215,12550515⟩,
  ⟨136,137,7,.progression 11,6670981044,45580789⟩,
  ⟨137,138,7,.progression 11,1574942849,10426622⟩,
  ⟨138,139,7,.progression 11,4548009005,29528135⟩,
  ⟨139,140,7,.progression 11,4360906741,27753672⟩,
  ⟨140,141,7,.progression 11,4153771325,25884945⟩,
  ⟨141,142,7,.progression 11,3978902998,24384958⟩,
  ⟨142,143,7,.progression 11,3789581367,22842357⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62526995222 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,7,.progression 11,4829520096,28730995⟩,
  ⟨144,145,6,.progression 11,5746237620,33810406⟩,
  ⟨145,146,6,.progression 11,3267392514,19056858⟩,
  ⟨146,147,6,.progression 11,3155163820,18331709⟩,
  ⟨147,148,6,.progression 11,3013468582,17457027⟩,
  ⟨148,149,6,.progression 10,2871305130,16356397⟩,
  ⟨149,150,6,.progression 10,4597671314,25817253⟩,
  ⟨150,151,6,.progression 10,5258327285,29088865⟩,
  ⟨151,152,6,.progression 10,4163424015,22731711⟩,
  ⟨152,153,6,.progression 10,4000589688,21664310⟩,
  ⟨153,154,6,.progression 10,3052557149,16410349⟩,
  ⟨154,155,6,.progression 10,4365021413,23356651⟩,
  ⟨155,156,6,.progression 10,2800499488,14958312⟩,
  ⟨156,157,6,.progression 10,4651881326,24859954⟩,
  ⟨157,158,6,.progression 10,3186392640,17076439⟩,
  ⟨158,159,6,.progression 10,3676282960,19792459⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62985234735 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3506354476,19030715⟩,
  ⟨160,161,6,.progression 10,3908910394,21435721⟩,
  ⟨161,162,6,.progression 10,4801018413,26668918⟩,
  ⟨162,163,6,.progression 10,4074246152,22986688⟩,
  ⟨163,192,6,.progression 10,2932353032,16809071⟩,
  ⟨192,193,6,.progression 10,3735051627,21839804⟩,
  ⟨193,194,6,.progression 10,3580985433,21368130⟩,
  ⟨194,195,6,.progression 10,3887697891,23632908⟩,
  ⟨195,196,6,.progression 10,2465035666,15416105⟩,
  ⟨196,197,6,.progression 10,5493312125,35334516⟩,
  ⟨197,198,6,.progression 10,3380498750,22372882⟩,
  ⟨198,199,6,.progression 10,4686416477,31906662⟩,
  ⟨199,200,5,.progression 10,3435440893,24233703⟩,
  ⟨200,201,5,.progression 10,3299322361,24008758⟩,
  ⟨201,202,5,.progression 10,3470115970,26171717⟩,
  ⟨202,256,5,.progression 10,3326370953,25979797⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 60362326708 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4345279795,35201587⟩,
  ⟨257,258,5,.progression 10,3063317488,25686915⟩,
  ⟨258,260,5,.progression 10,3987330243,34860033⟩,
  ⟨260,261,5,.progression 10,4329337200,39370427⟩,
  ⟨261,262,5,.progression 10,3175395891,30028625⟩,
  ⟨262,264,5,.progression 10,3275175502,32276410⟩,
  ⟨264,265,4,.progression 10,5163053867,52965519⟩,
  ⟨265,266,4,.progression 10,3215605673,34522969⟩,
  ⟨266,267,4,.progression 10,3694242642,41429327⟩,
  ⟨267,269,4,.progression 10,2945001445,34544439⟩,
  ⟨269,270,4,.progression 10,3961673142,48408218⟩,
  ⟨270,271,4,.progression 10,3965967796,50791303⟩,
  ⟨271,273,4,.progression 10,3811189545,50878415⟩,
  ⟨273,274,4,.progression 10,3977419401,55630493⟩,
  ⟨274,275,4,.progression 9,3654457855,53379576⟩,
  ⟨275,277,2,.progression 9,3661130335,55698581⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 60901250657 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 9,3644975748,58048375⟩,
  ⟨278,279,3,.progression 9,3628988629,60428019⟩,
  ⟨279,281,3,.progression 9,3999242020,69827034⟩,
  ⟨281,282,3,.geometry,3324971190,57672500⟩,
  ⟨282,283,3,.geometry,3914527265,64234236⟩,
  ⟨283,284,3,.geometry,3636720187,56602681⟩,
  ⟨284,286,1,.geometry,3714140399,54917837⟩,
  ⟨286,287,1,.geometry,4087944268,57142908⟩,
  ⟨287,288,1,.geometry,3498044153,46230083⟩,
  ⟨288,290,1,.geometry,3946603638,49454889⟩,
  ⟨290,291,1,.geometry,3123142746,37095946⟩,
  ⟨291,320,1,.geometry,4173375117,46919423⟩,
  ⟨320,322,1,.geometry,3475754557,36916799⟩,
  ⟨322,323,1,.geometry,3506248489,35302029⟩,
  ⟨323,325,1,.geometry,4164137375,39631437⟩,
  ⟨325,326,1,.geometry,4063168427,36424953⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 60708833357 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3828700019,32445018⟩,
  ⟨327,328,0,.geometry,3604156371,28910225⟩,
  ⟨328,330,0,.geometry,3656842538,27819579⟩,
  ⟨330,331,0,.geometry,3694396344,26600223⟩,
  ⟨331,332,0,.geometry,3598696792,24515059⟩,
  ⟨332,334,0,.geometry,4105153480,26497407⟩,
  ⟨334,335,0,.geometry,3821714226,23354023⟩,
  ⟨335,336,0,.geometry,3718484040,21496294⟩,
  ⟨336,340,0,.geometry,3616885452,19762845⟩,
  ⟨340,341,0,.geometry,4126893474,21343329⟩,
  ⟨341,345,0,.geometry,3960589437,19361221⟩,
  ⟨345,349,0,.geometry,3567906074,16463997⟩,
  ⟨349,352,0,.geometry,3874670194,16907316⟩,
  ⟨352,384,0,.geometry,3939276816,16246795⟩,
  ⟨384,389,0,.geometry,3614675163,14032452⟩,
  ⟨389,394,0,.geometry,3995517712,14669884⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 61074983799 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,12,.geometry,4051732127,14052200⟩,
  ⟨398,402,12,.geometry,4062815995,13345070⟩,
  ⟨402,407,12,.geometry,3994489477,12411360⟩,
  ⟨407,411,12,.geometry,3700347399,10901274⟩,
  ⟨411,418,12,.geometry,3960355628,11029621⟩,
  ⟨418,452,12,.geometry,3771483946,9949743⟩,
  ⟨452,458,12,.geometry,4174455025,10405546⟩,
  ⟨458,463,12,.geometry,3779243829,8901729⟩,
  ⟨463,470,12,.geometry,3872793613,8623664⟩,
  ⟨470,475,12,.geometry,4366393430,9175885⟩,
  ⟨475,482,12,.geometry,3944674743,7826838⟩,
  ⟨482,516,12,.geometry,4028885690,7539989⟩,
  ⟨516,522,12,.geometry,3944766419,6971293⟩,
  ⟨522,528,12,.geometry,3995027595,6661818⟩,
  ⟨528,533,12,.geometry,4417728965,6937793⟩,
  ⟨533,540,12,.geometry,3903168645,5775603⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 64118871952 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,4017630141,5602710⟩,
  ⟨546,581,12,.geometry,4233008262,5556781⟩,
  ⟨581,589,12,.geometry,4264279401,5267553⟩,
  ⟨589,596,12,.geometry,4200604402,4879017⟩,
  ⟨596,604,12,.geometry,4394952083,4798045⟩,
  ⟨604,611,12,.geometry,4361138665,4478110⟩,
  ⟨611,647,12,.geometry,4226355055,4071497⟩,
  ⟨647,654,12,.geometry,4347805545,3933102⟩,
  ⟨654,662,12,.geometry,4325431388,3673428⟩,
  ⟨662,674,12,.geometry,4646035661,3697902⟩,
  ⟨674,716,11,.geometry,4504945257,3373237⟩,
  ⟨716,728,11,.geometry,4638073549,3274978⟩,
  ⟨728,769,11,.geometry,4578576605,3049831⟩,
  ⟨769,782,11,.geometry,4540813910,2849385⟩,
  ⟨782,785,11,.geometry,629505221,381546⟩,
  ⟨785,795,11,.off,4135120674,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 66103162941 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,11,.off,4648576928,0⟩,
  ⟨837,852,11,.off,4700821448,0⟩,
  ⟨852,866,11,.off,4744355880,0⟩,
  ⟨866,910,11,.off,4761445473,0⟩,
  ⟨910,924,11,.off,4783942326,0⟩,
  ⟨924,968,11,.off,4984428342,0⟩,
  ⟨968,981,11,.off,4935099911,0⟩,
  ⟨981,1024,11,.off,5056276989,0⟩,
  ⟨1024,1037,11,.off,4944104604,0⟩,
  ⟨1037,1051,11,.off,5252530144,0⟩,
  ⟨1051,1097,11,.off,5094835430,0⟩,
  ⟨1097,1155,11,.off,5125837960,0⟩,
  ⟨1155,1163,11,.off,1371582677,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 170509 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 170509 60403838112 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149572359362 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68364723881) (y := 81207635481) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 236347368175 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86775008813) (y := 149572359362) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 123347561443 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62985234735) (y := 60362326708) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 185874556665 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62526995222) (y := 123347561443) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 422221924840 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 236347368175) (y := 185874556665) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 121783817156 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 60708833357) (y := 61074983799) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 182685067813 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 60901250657) (y := 121783817156) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_170509 (atoms : Atoms) : Ideal.Paid params 45110 170509 126507001053 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 170509)
    (x := 66103162941) (y := 60403838112) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_170509 (atoms : Atoms) : Ideal.Paid params 20670 170509 190625873005 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 170509)
    (x := 64118871952) (y := 126507001053) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_170509 atoms)

private theorem M1996_170509 (atoms : Atoms) : Ideal.Paid params 1996 170509 373310940818 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 170509)
    (x := 182685067813) (y := 190625873005) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_170509 atoms)

private theorem M29_170509 (atoms : Atoms) : Ideal.Paid params 29 170509 795532865658 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 170509)
    (x := 422221924840) (y := 373310940818) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_170509 atoms)

private theorem budget : ticks 204324091144 ≤ params.sharpMainLo - ticks 795532865658 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 204324091144 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 795532865658) (amount := 204324091144)
    valid logRange (M29_170509 atoms) budget

end Ideal.G207
