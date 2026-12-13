import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G235 and Blocks.VerifiedGroups.V235. -/
namespace Ideal.G235

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1011000000000000,1022121000000000,29,183021⟩
def heads : Array DesignQuote := #[
  ⟨1,4,14232268034170209970,4748894967445434878,6501587748866815584523813⟩,
  ⟨1,5,27573099258265519045,7522199771268556295,6039465090246380163074817⟩,
  ⟨1,6,47247408173558894208,11252138928769990382,5752630336619903004934060⟩,
  ⟨2,5,35489095643378121503,8506878780266428619,5927918241613861268242300⟩,
  ⟨2,6,64671735895580466863,13365615314380138810,5578338385631592231758253⟩,
  ⟨2,7,104299613132459605430,19610225232202088609,5297479356039000014412096⟩,
  ⟨2,8,156117903342374982372,27356498966680459924,5089415510131915257654691⟩,
  ⟨3,8,235541773709268408740,35673250092112096068,5021796269233333389723887⟩,
  ⟨4,8,348553974397075115627,46013418377527516934,5005687467702595575839456⟩,
  ⟨5,8,472890810816338642769,56030884273870226958,5000934050857459827480116⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,9,.progression 6,17925961260,660481594⟩,
  ⟨10,11,10,.geometry,0,0⟩,
  ⟨11,12,9,.progression 6,16735668821,581336004⟩,
  ⟨12,13,10,.geometry,0,0⟩,
  ⟨13,14,10,.geometry,0,0⟩,
  ⟨14,15,10,.geometry,0,0⟩,
  ⟨15,16,10,.geometry,0,0⟩,
  ⟨16,17,10,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13955696346,417182062⟩,
  ⟨18,19,10,.geometry,0,0⟩,
  ⟨19,20,10,.geometry,0,0⟩,
  ⟨20,22,8,.progression 6,12565735675,346007756⟩,
  ⟨22,24,8,.progression 6,11970054652,317752922⟩,
  ⟨24,25,10,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10934116442,270393980⟩,
  ⟨27,28,10,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86680387514 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,10,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9679095625,218068839⟩,
  ⟨31,32,10,.geometry,0,0⟩,
  ⟨32,33,10,.geometry,0,0⟩,
  ⟨33,35,8,.progression 4,8683790355,180287339⟩,
  ⟨35,66,8,.progression 4,8398591381,169904588⟩,
  ⟨66,67,10,.geometry,0,0⟩,
  ⟨67,70,8,.progression 4,7640030345,143858248⟩,
  ⟨70,72,8,.progression 2,7205171800,129996389⟩,
  ⟨72,75,8,.progression 3,7008011911,123646827⟩,
  ⟨75,76,10,.geometry,0,0⟩,
  ⟨76,79,8,.progression 3,6473309256,107183988⟩,
  ⟨79,80,8,.progression 1,6161278974,98182175⟩,
  ⟨80,81,10,.geometry,0,0⟩,
  ⟨81,82,8,.progression 1,5743563680,86585864⟩,
  ⟨82,83,10,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68250557584 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,8,.progression 1,5269950600,74461806⟩,
  ⟨84,85,7,.progression 1,10026808502,136712101⟩,
  ⟨85,86,7,.progression 1,9470022906,124171757⟩,
  ⟨86,87,7,.progression 0,4525447267,57313828⟩,
  ⟨87,88,10,.geometry,0,0⟩,
  ⟨88,89,10,.geometry,0,0⟩,
  ⟨89,90,7,.progression 0,7930925663,90877584⟩,
  ⟨90,91,7,.progression 0,3734291623,40997069⟩,
  ⟨91,92,7,.progression 0,3680017117,39987808⟩,
  ⟨92,93,7,.progression 0,6824846271,70553151⟩,
  ⟨93,94,7,.progression 13,3261255963,32708948⟩,
  ⟨94,95,7,.progression 13,3142445795,30614604⟩,
  ⟨95,96,7,.progression 13,6029004610,56896537⟩,
  ⟨96,97,7,.progression 13,5695980119,51516983⟩,
  ⟨97,98,10,.geometry,0,0⟩,
  ⟨98,99,7,.progression 13,10527701533,90058540⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81015568685 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,10,.geometry,0,0⟩,
  ⟨128,129,7,.progression 13,2434310209,19771733⟩,
  ⟨129,130,7,.progression 13,6817354812,53098223⟩,
  ⟨130,131,7,.progression 13,6497187854,49233765⟩,
  ⟨131,132,7,.progression 13,2052501367,15115948⟩,
  ⟨132,133,7,.progression 13,3966208355,28722100⟩,
  ⟨133,134,7,.progression 13,5685521406,40328347⟩,
  ⟨134,135,7,.progression 13,3662652227,25604694⟩,
  ⟨135,136,7,.progression 13,1763777581,12150597⟩,
  ⟨136,137,7,.progression 12,6637996947,43993025⟩,
  ⟨137,138,7,.progression 12,1566656802,10025927⟩,
  ⟨138,139,7,.progression 12,4523070344,28318517⟩,
  ⟨139,140,7,.progression 12,4335879338,26535744⟩,
  ⟨140,141,7,.progression 12,4128641170,24657381⟩,
  ⟨141,142,7,.progression 12,3953681716,23148855⟩,
  ⟨142,143,7,.progression 12,3764256775,21596562⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62211998321 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,7,.progression 12,4795625911,27057925⟩,
  ⟨144,145,7,.progression 12,5707266468,31702851⟩,
  ⟨145,146,7,.progression 12,3246466954,17781744⟩,
  ⟨146,147,7,.progression 12,3135769378,17049665⟩,
  ⟨147,148,6,.progression 12,2995056251,16165887⟩,
  ⟨148,149,6,.progression 12,2852814465,15326629⟩,
  ⟨149,150,6,.progression 11,4566745084,24447781⟩,
  ⟨150,151,6,.progression 11,5221059519,27432733⟩,
  ⟨151,152,6,.progression 11,4132228576,21340246⟩,
  ⟨152,153,6,.progression 11,3969285443,20263964⟩,
  ⟨153,154,6,.progression 11,3027410344,15281622⟩,
  ⟨154,155,6,.progression 11,4327144028,21650717⟩,
  ⟨155,156,6,.progression 11,2775163566,13814136⟩,
  ⟨156,157,6,.progression 11,4607342504,22841212⟩,
  ⟨157,158,6,.progression 11,3154463269,15625008⟩,
  ⟨158,159,6,.progression 11,3637836861,18040049⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62477500790 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 11,3467750409,17265387⟩,
  ⟨160,161,6,.progression 11,3863694464,19361628⟩,
  ⟨161,162,6,.progression 11,4742652807,23983347⟩,
  ⟨162,163,6,.progression 11,4022156699,20582425⟩,
  ⟨163,192,6,.progression 11,2893146084,14994436⟩,
  ⟨192,193,6,.progression 11,3682567808,19403282⟩,
  ⟨193,194,6,.progression 11,3528309110,18915860⟩,
  ⟨194,195,6,.progression 11,3828253257,20859077⟩,
  ⟨195,196,6,.progression 11,2425232338,13552676⟩,
  ⟨196,197,6,.progression 11,5400064144,30955940⟩,
  ⟨197,198,6,.progression 11,3320324129,19539300⟩,
  ⟨198,199,6,.progression 11,4599183685,27788019⟩,
  ⟨199,200,6,.progression 11,3374656858,21043129⟩,
  ⟨200,201,6,.progression 11,3244108022,20799357⟩,
  ⟨201,202,6,.progression 11,3415904354,22618301⟩,
  ⟨202,256,5,.progression 11,3274238598,22404488⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 59416309418 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 11,4273923535,30295703⟩,
  ⟨257,258,5,.progression 11,3010808946,22068637⟩,
  ⟨258,260,5,.progression 11,3915435351,29892617⟩,
  ⟨260,261,5,.progression 11,4247548977,33705575⟩,
  ⟨261,262,5,.progression 11,3112621715,25670375⟩,
  ⟨262,264,5,.progression 11,3207314201,27553390⟩,
  ⟨264,265,5,.progression 11,5057809011,45161009⟩,
  ⟨265,266,5,.progression 11,3154949651,29400754⟩,
  ⟨266,267,5,.progression 11,3630135061,35245797⟩,
  ⟨267,269,4,.progression 11,2896510583,29360044⟩,
  ⟨269,270,4,.progression 11,3893548114,41110190⟩,
  ⟨270,271,4,.progression 11,3894313500,43097918⟩,
  ⟨271,273,4,.progression 11,3739283699,43142849⟩,
  ⟨273,274,4,.progression 11,3898669147,47140120⟩,
  ⟨274,275,4,.progression 11,3578706676,45262401⟩,
  ⟨275,277,4,.progression 11,3583028321,47332759⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 59670046626 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3573610160,49339393⟩,
  ⟨278,279,4,.progression 10,3564794227,51317855⟩,
  ⟨279,281,4,.progression 10,3936853854,59250767⟩,
  ⟨281,282,3,.progression 10,3272225066,51403043⟩,
  ⟨282,283,3,.progression 10,3849353688,63361110⟩,
  ⟨283,284,3,.geometry,3573348742,57167955⟩,
  ⟨284,286,3,.geometry,3649119199,55466285⟩,
  ⟨286,287,3,.geometry,4016510828,57713576⟩,
  ⟨287,288,3,.geometry,3437032907,46691769⟩,
  ⟨288,290,1,.geometry,3876053954,49948780⟩,
  ⟨290,291,1,.geometry,3064717498,37466411⟩,
  ⟨291,320,1,.geometry,4091618169,47387992⟩,
  ⟨320,322,1,.geometry,3404379192,37285475⟩,
  ⟨322,323,1,.geometry,3431027089,35654578⟩,
  ⟨323,325,1,.geometry,4070646812,40027222⟩,
  ⟨325,326,1,.geometry,3967493089,36788716⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 59555055401 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3734475116,32769035⟩,
  ⟨327,328,1,.geometry,3516026735,29198941⟩,
  ⟨328,330,1,.geometry,3575443258,28097403⟩,
  ⟨330,331,1,.geometry,3620889851,26865870⟩,
  ⟨331,332,0,.geometry,3534793804,24759881⟩,
  ⟨332,334,0,.geometry,4028836126,26762026⟩,
  ⟨334,335,0,.geometry,3747319841,23587251⟩,
  ⟨335,336,0,.geometry,3642683302,21710968⟩,
  ⟨336,340,0,.geometry,3539666688,19960208⟩,
  ⟨340,341,0,.geometry,4034776743,21556475⟩,
  ⟨341,345,0,.geometry,3868116670,19554573⟩,
  ⟨345,349,0,.geometry,3480731703,16628414⟩,
  ⟨349,352,0,.geometry,3775804242,17076160⟩,
  ⟨352,384,0,.geometry,3834336627,16409043⟩,
  ⟨384,389,0,.geometry,3513897479,14172586⟩,
  ⟨389,394,0,.geometry,3879432418,14816383⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 59681155820 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3942794156,14192531⟩,
  ⟨398,402,0,.geometry,3966366811,13478338⟩,
  ⟨402,407,0,.geometry,3912975524,12535303⟩,
  ⟨407,411,13,.geometry,3629181818,11010136⟩,
  ⟨411,418,13,.geometry,3880532298,11139765⟩,
  ⟨418,452,13,.geometry,3691997228,10049102⟩,
  ⟨452,458,13,.geometry,4082320676,10509456⟩,
  ⟨458,463,13,.geometry,3691954381,8990621⟩,
  ⟨463,470,13,.geometry,3779277612,8709779⟩,
  ⟨470,475,13,.geometry,4256090816,9267514⟩,
  ⟨475,482,13,.geometry,3840531983,7904994⟩,
  ⟨482,516,13,.geometry,3917715500,7615280⟩,
  ⟨516,522,13,.geometry,3831178780,7040906⟩,
  ⟨522,528,13,.geometry,3875003890,6728339⟩,
  ⟨528,533,13,.geometry,4279161834,7007069⟩,
  ⟨533,540,13,.geometry,3775493504,5833273⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 62504589217 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,13,.geometry,3880703768,5658652⟩,
  ⟨546,581,13,.geometry,4082695710,5612264⟩,
  ⟨581,589,13,.geometry,4106601078,5320148⟩,
  ⟨589,596,13,.geometry,4038917392,4927731⟩,
  ⟨596,604,13,.geometry,4218959947,4845949⟩,
  ⟨604,611,13,.geometry,4179687327,4522819⟩,
  ⟨611,647,13,.geometry,4043526685,4112146⟩,
  ⟨647,654,13,.geometry,4152531018,3972367⟩,
  ⟨654,662,13,.geometry,4123882953,3710100⟩,
  ⟨662,674,13,.geometry,4421417318,3734817⟩,
  ⟨674,716,13,.geometry,4298098610,3406908⟩,
  ⟨716,728,13,.geometry,4449594834,3307667⟩,
  ⟨728,769,13,.geometry,4417138824,3080271⟩,
  ⟨769,782,12,.geometry,4396207790,2877823⟩,
  ⟨782,795,12,.geometry,4606924132,2845410⟩,
  ⟨795,837,12,.geometry,4487756748,2615127⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 67969194333 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,844,12,.geometry,2121213441,1182481⟩,
  ⟨844,852,12,.off,2409098293,0⟩,
  ⟨852,866,12,.off,4566277286,0⟩,
  ⟨866,910,12,.off,4575450283,0⟩,
  ⟨910,924,12,.off,4589572675,0⟩,
  ⟨924,968,12,.off,4773938035,0⟩,
  ⟨968,981,12,.off,4718522340,0⟩,
  ⟨981,1024,12,.off,4825823005,0⟩,
  ⟨1024,1037,12,.off,4710333197,0⟩,
  ⟨1037,1051,12,.off,4994858389,0⟩,
  ⟨1051,1097,12,.off,4835788851,0⟩,
  ⟨1097,1155,12,.off,4855892232,0⟩,
  ⟨1155,1182,12,.off,5078801250,0⟩,
  ⟨1182,1229,12,.off,3594553167,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 183021 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 183021 60651304925 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149266126269 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68250557584) (y := 81015568685) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235946513783 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86680387514) (y := 149266126269) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 121893810208 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62477500790) (y := 59416309418) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 184105808529 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62211998321) (y := 121893810208) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 420052322312 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235946513783) (y := 184105808529) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 119236211221 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 59555055401) (y := 59681155820) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 178906257847 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 59670046626) (y := 119236211221) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_183021 (atoms : Atoms) : Ideal.Paid params 45110 183021 128620499258 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 98458) (c := 183021)
    (x := 67969194333) (y := 60651304925) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_183021 (atoms : Atoms) : Ideal.Paid params 20670 183021 191125088475 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 183021)
    (x := 62504589217) (y := 128620499258) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_183021 atoms)

private theorem M1996_183021 (atoms : Atoms) : Ideal.Paid params 1996 183021 370031346322 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 183021)
    (x := 178906257847) (y := 191125088475) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_183021 atoms)

private theorem M29_183021 (atoms : Atoms) : Ideal.Paid params 29 183021 790083668634 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 183021)
    (x := 420052322312) (y := 370031346322) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_183021 atoms)

private theorem budget : ticks 209795807583 ≤ params.sharpMainLo - ticks 790083668634 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 209795807583 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 790083668634) (amount := 209795807583)
    valid logRange (M29_183021 atoms) budget

end Ideal.G235
