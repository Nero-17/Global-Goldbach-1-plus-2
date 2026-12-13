import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G198 and Blocks.VerifiedGroups.V198. -/
namespace Ideal.G198

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨642347354559107,650697870168375,29,153488⟩
def heads : Array DesignQuote := #[
  ⟨1,4,17855209380182709711,5957762381434481909,6501587862725219103151597⟩,
  ⟨1,5,34592058516854407378,9437033063505800084,6039465196011906961015821⟩,
  ⟨1,6,59274624526572079581,14116456666246662843,5752630437362264941759133⟩,
  ⟨2,5,44523134304596372061,10672369620286178223,5927918345425935064638221⟩,
  ⟨2,6,81134453035439614259,16767934576488091554,5578338483321683853669132⟩,
  ⟨2,7,130849930430743506747,24602157550500363040,5297479448810576043146958⟩,
  ⟨2,8,195858991998169240757,34320304312629085767,5089415599259794048117959⟩,
  ⟨3,8,295500840237972884315,44754147834231212265,5021796357177037004331700⟩,
  ⟨4,8,437281190703183394724,57726484778058917296,5005687555364195418917321⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17939927668,669061805⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16748515732,590013134⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13968681318,426115474⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12578849956,354147499⟩,
  ⟨22,24,8,.progression 5,11983228527,324699418⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10947401288,276851399⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86807493218 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 4,9692529723,223707802⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 4,8697357098,184684411⟩,
  ⟨35,66,8,.progression 4,8412200407,174325234⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 3,7653754677,147506273⟩,
  ⟨70,72,8,.progression 3,7218966341,132760128⟩,
  ⟨72,75,8,.progression 3,7021841357,126395696⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,8,.progression 1,6487235269,109713113⟩,
  ⟨79,80,7,.progression 1,6175074808,100566175⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5756004886,88997338⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68403620736 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5280855113,76906837⟩,
  ⟨84,85,7,.progression 0,10047119589,140867372⟩,
  ⟨85,86,7,.progression 0,9490440460,127317941⟩,
  ⟨86,87,7,.progression 0,4535698488,58814068⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 0,7951676529,93943151⟩,
  ⟨90,91,7,.progression 0,3744722865,42544570⟩,
  ⟨91,92,7,.progression 0,3690462789,41538981⟩,
  ⟨92,93,7,.progression 12,6845877911,72709516⟩,
  ⟨93,94,7,.progression 12,3271814280,33577490⟩,
  ⟨94,95,7,.progression 12,3153039151,31488574⟩,
  ⟨95,96,7,.progression 12,6050269861,58656656⟩,
  ⟨96,97,7,.progression 12,5717351233,53293603⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 12,10570742034,93658046⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81275387108 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 12,2445143921,20683032⟩,
  ⟨129,130,7,.progression 12,6850049207,55862320⟩,
  ⟨130,131,7,.progression 12,6530017773,52018982⟩,
  ⟨131,132,7,.progression 12,2063495122,16052224⟩,
  ⟨132,133,7,.progression 12,3988261192,30604800⟩,
  ⟨133,134,7,.progression 11,5718729131,42780717⟩,
  ⟨134,135,7,.progression 11,3684855587,26965707⟩,
  ⟨135,136,7,.progression 11,1774914786,12691036⟩,
  ⟨136,137,7,.progression 11,6682775961,46148564⟩,
  ⟨137,138,7,.progression 11,1577905890,10569908⟩,
  ⟨138,139,7,.progression 11,4556926922,29960687⟩,
  ⟨139,140,7,.progression 11,4369856392,28189196⟩,
  ⟨140,141,7,.progression 11,4162757719,26323914⟩,
  ⟨141,142,7,.progression 11,3987921979,24826981⟩,
  ⟨142,143,7,.progression 11,3798637290,23287846⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62639214786 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4838610380,29329275⟩,
  ⟨144,145,6,.progression 11,5757081608,34564056⟩,
  ⟨145,146,6,.progression 11,3273929801,19512831⟩,
  ⟨146,147,6,.progression 11,3161721391,18790160⟩,
  ⟨147,148,6,.progression 10,3020052722,17792763⟩,
  ⟨148,149,6,.progression 10,2877917282,16648327⟩,
  ⟨149,150,6,.progression 10,4608730350,26306969⟩,
  ⟨150,151,6,.progression 10,5271654017,29681088⟩,
  ⟨151,152,6,.progression 10,4174579320,23229291⟩,
  ⟨152,153,6,.progression 10,4011783901,22165066⟩,
  ⟨153,154,6,.progression 10,3061549498,16813975⟩,
  ⟨154,155,6,.progression 10,4378566141,23966683⟩,
  ⟨155,156,6,.progression 10,2809559464,15367462⟩,
  ⟨156,157,6,.progression 10,4667808145,25581844⟩,
  ⟨157,158,6,.progression 10,3197810394,17595462⟩,
  ⟨158,159,6,.progression 10,3690031058,20419110⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 63159149834 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3520159063,19661986⟩,
  ⟨160,161,6,.progression 10,3925079343,22177404⟩,
  ⟨161,162,6,.progression 10,4821889609,27629262⟩,
  ⟨162,163,6,.progression 10,4092873032,23846438⟩,
  ⟨163,192,6,.progression 10,2946373205,17457974⟩,
  ⟨192,193,6,.progression 10,3753819529,22711090⟩,
  ⟨193,194,6,.progression 10,3599822174,22245047⟩,
  ⟨194,195,6,.progression 10,3908954941,24624813⟩,
  ⟨195,196,6,.progression 10,2479269100,16082456⟩,
  ⟨196,197,6,.progression 10,5526657050,36900268⟩,
  ⟨197,198,6,.progression 10,3402016838,23386154⟩,
  ⟨198,199,5,.progression 10,4708932210,33379464⟩,
  ⟨199,200,5,.progression 10,3452201409,25374633⟩,
  ⟨200,201,5,.progression 10,3316141843,25156421⟩,
  ⟨201,202,5,.progression 10,3488689642,27442397⟩,
  ⟨202,256,5,.progression 10,3345013175,27258307⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 60683226277 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4370796371,36955902⟩,
  ⟨257,258,5,.progression 10,3082094232,26980789⟩,
  ⟨258,260,5,.progression 10,4013039431,36636351⟩,
  ⟨260,261,5,.progression 10,4358584183,41396144⟩,
  ⟨261,262,5,.progression 10,3197843564,31587109⟩,
  ⟨262,264,4,.progression 10,3294447400,33965333⟩,
  ⟨264,265,4,.progression 10,5189332921,55756366⟩,
  ⟨265,266,4,.progression 10,3232813109,36354643⟩,
  ⟨266,267,4,.progression 10,3714970204,43640520⟩,
  ⟨267,269,4,.progression 10,2962341489,36398347⟩,
  ⟨269,270,4,.progression 10,3986034248,51017949⟩,
  ⟨270,271,4,.progression 10,3991590947,53542411⟩,
  ⟨271,273,4,.progression 10,3836902648,53644608⟩,
  ⟨273,274,4,.progression 10,4005580024,58666600⟩,
  ⟨274,275,2,.progression 9,3679824529,56211072⟩,
  ⟨275,277,3,.progression 9,3678722237,58670244⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 61306341925 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 9,3662903747,61162655⟩,
  ⟨278,279,3,.progression 9,3647705426,63685760⟩,
  ⟨279,281,3,.geometry,4020925892,72789877⟩,
  ⟨281,282,3,.geometry,3343832891,57487352⟩,
  ⟨282,283,3,.geometry,3937832949,64028023⟩,
  ⟨283,284,1,.geometry,3656373470,56420968⟩,
  ⟨284,286,1,.geometry,3734706041,54741532⟩,
  ⟨286,287,1,.geometry,4111723169,56959460⟩,
  ⟨287,288,1,.geometry,3519406448,46081669⟩,
  ⟨288,290,1,.geometry,3971831785,49296123⟩,
  ⟨290,291,1,.geometry,3144035268,36976855⟩,
  ⟨291,320,1,.geometry,4202610916,46768796⟩,
  ⟨320,322,1,.geometry,3501277963,36798284⟩,
  ⟨322,323,1,.geometry,3533147214,35188698⟩,
  ⟨323,325,1,.geometry,4197569045,39504207⟩,
  ⟨325,326,1,.geometry,4097381359,36308017⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 61097461859 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,0,.geometry,3856551072,32340859⟩,
  ⟨327,328,0,.geometry,3624011275,28817414⟩,
  ⟨328,330,0,.geometry,3677947644,27730270⟩,
  ⟨330,331,0,.geometry,3716763762,26514828⟩,
  ⟨331,332,0,.geometry,3621548121,24436358⟩,
  ⟨332,334,0,.geometry,4132444112,26412342⟩,
  ⟨334,335,0,.geometry,3848317216,23279050⟩,
  ⟨335,336,0,.geometry,3745589933,21427284⟩,
  ⟨336,340,0,.geometry,3644498422,19699401⟩,
  ⟨340,341,0,.geometry,4159833869,21274811⟩,
  ⟨341,345,0,.geometry,3993657148,19299067⟩,
  ⟨345,349,0,.geometry,3599079110,16411143⟩,
  ⟨349,352,0,.geometry,3910024070,16853039⟩,
  ⟨352,384,0,.geometry,3976802804,16194639⟩,
  ⟨384,389,0,.geometry,3650712664,13987405⟩,
  ⟨389,394,12,.geometry,4022253246,14622791⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 61529335169 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,12,.geometry,4075970992,14007090⟩,
  ⟨398,402,12,.geometry,4088290022,13302229⟩,
  ⟨402,407,12,.geometry,4020752891,12371517⟩,
  ⟨407,411,12,.geometry,3725795788,10866279⟩,
  ⟨411,418,12,.geometry,3988899975,10994214⟩,
  ⟨418,452,12,.geometry,3799907923,9917803⟩,
  ⟨452,458,12,.geometry,4207401719,10372143⟩,
  ⟨458,463,12,.geometry,3810458016,8873154⟩,
  ⟨463,470,12,.geometry,3906234378,8595982⟩,
  ⟨470,475,12,.geometry,4405836987,9146430⟩,
  ⟨475,482,12,.geometry,3981915574,7801714⟩,
  ⟨482,516,12,.geometry,4068639488,7515786⟩,
  ⟨516,522,12,.geometry,3985384682,6948916⟩,
  ⟨522,528,12,.geometry,4037947357,6640434⟩,
  ⟨528,533,12,.geometry,4467279746,6915524⟩,
  ⟨533,540,12,.geometry,3948824515,5757065⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 64669566333 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,4066594197,5584727⟩,
  ⟨546,581,12,.geometry,4286759135,5538946⟩,
  ⟨581,589,12,.geometry,4320664230,5250647⟩,
  ⟨589,596,12,.geometry,4258422713,4863358⟩,
  ⟨596,604,12,.geometry,4457885823,4782646⟩,
  ⟨604,611,12,.geometry,4426024583,4463739⟩,
  ⟨611,647,12,.geometry,4291733391,4058432⟩,
  ⟨647,654,12,.geometry,4417634552,3920481⟩,
  ⟨654,662,12,.geometry,4397503907,3661641⟩,
  ⟨662,674,11,.geometry,4703775082,3686037⟩,
  ⟨674,716,11,.geometry,4550060521,3362413⟩,
  ⟨716,728,11,.geometry,4686583586,3264471⟩,
  ⟨728,769,11,.geometry,4628539319,3040047⟩,
  ⟨769,775,11,.geometry,1784594167,1123186⟩,
  ⟨775,782,11,.off,2806910922,0⟩,
  ⟨782,795,11,.off,4821727733,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 66962014632 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,11,.off,4706085265,0⟩,
  ⟨837,852,11,.off,4761403760,0⟩,
  ⟨852,866,11,.off,4808035723,0⟩,
  ⟨866,910,11,.off,4827956244,0⟩,
  ⟨910,924,11,.off,4853447754,0⟩,
  ⟨924,968,11,.off,5059698421,0⟩,
  ⟨968,981,11,.off,5012546759,0⟩,
  ⟨981,1024,11,.off,5138685959,0⟩,
  ⟨1024,1037,11,.off,5027699865,0⟩,
  ⟨1037,1051,11,.off,5344672026,0⟩,
  ⟨1051,1053,11,.off,536030675,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 153488 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 153488 50076262451 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149679007844 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68403620736) (y := 81275387108) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 236486501062 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86807493218) (y := 149679007844) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 123842376111 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 63159149834) (y := 60683226277) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 186481590897 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62639214786) (y := 123842376111) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 422968091959 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 236486501062) (y := 186481590897) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 122626797028 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 61097461859) (y := 61529335169) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 183933138953 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 61306341925) (y := 122626797028) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_153488 (atoms : Atoms) : Ideal.Paid params 45110 153488 117038277083 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 153488)
    (x := 66962014632) (y := 50076262451) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_153488 (atoms : Atoms) : Ideal.Paid params 20670 153488 181707843416 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 153488)
    (x := 64669566333) (y := 117038277083) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_153488 atoms)

private theorem M1996_153488 (atoms : Atoms) : Ideal.Paid params 1996 153488 365640982369 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 153488)
    (x := 183933138953) (y := 181707843416) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_153488 atoms)

private theorem M29_153488 (atoms : Atoms) : Ideal.Paid params 29 153488 788609074328 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 153488)
    (x := 422968091959) (y := 365640982369) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_153488 atoms)

private theorem budget : ticks 211239835727 ≤ params.sharpMainLo - ticks 788609074328 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 211239835727 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 788609074328) (amount := 211239835727)
    valid logRange (M29_153488 atoms) budget

end Ideal.G198
