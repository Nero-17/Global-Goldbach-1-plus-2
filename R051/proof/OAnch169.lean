import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G169 and Blocks.VerifiedGroups.V169. -/
namespace Ideal.G169

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨444500000000000,450278500000000,29,138166⟩
def heads : Array DesignQuote := #[
  ⟨1,4,21464177715120328292,7161966248865336084,6501587976144379196277477⟩,
  ⟨1,5,41583946630833220984,11344479346955985109,6039465301369411067130304⟩,
  ⟨1,6,71255453548149372158,16969724491241947898,5752630537715982573176886⟩,
  ⟨2,5,53522328931464735378,12829506469424125661,5927918448837522208370641⟩,
  ⟨2,6,97533673724477573135,20157128433691366664,5578338580634906231364913⟩,
  ⟨2,7,157297844032984586850,29574832083774131435,5297479541224257497702191⟩,
  ⟨2,8,235446801713761864542,41257244817920076030,5089415688043834934853405⟩,
  ⟨3,8,355228641467406325282,53800013455440710993,5021796444781471031159946⟩,
  ⟨4,8,525666173132523604342,69394364725662587788,5005687642687613975325809⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17952555079,677608919⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16761227698,598656793⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13981616201,434500272⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12591913649,360439709⟩,
  ⟨22,24,8,.progression 5,11996351585,331040602⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 4,10960634889,283124678⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86929670074 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 4,9705912000,228013191⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 2,8710871509,188952939⟩,
  ⟨35,66,8,.progression 3,8425756937,177911686⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 3,7667426069,150206677⟩,
  ⟨70,72,7,.progression 1,7232123928,135279533⟩,
  ⟨72,75,7,.progression 1,7034352317,128798049⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 1,6497991898,112068650⟩,
  ⟨79,80,7,.progression 1,6184996826,102940978⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5765993562,91399509⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68540996258 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 0,5290924453,78485642⟩,
  ⟨84,85,7,.progression 0,10067352328,143806244⟩,
  ⟨85,86,7,.progression 0,9510779256,130284687⟩,
  ⟨86,87,7,.progression 0,4545910166,60308519⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 12,7972347352,96905020⟩,
  ⟨90,91,7,.progression 12,3755113870,43541277⟩,
  ⟨91,92,7,.progression 12,3700868168,42425058⟩,
  ⟨92,93,7,.progression 12,6866828424,74426758⟩,
  ⟨93,94,7,.progression 12,3282331870,34442682⟩,
  ⟨94,95,7,.progression 12,3163591644,32359173⟩,
  ⟨95,96,7,.progression 12,6071453084,60409985⟩,
  ⟨96,97,7,.progression 12,5738639910,55063370⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 12,10613616512,97243668⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81529459120 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 12,2455935844,21590815⟩,
  ⟨129,130,7,.progression 12,6882617487,58615753⟩,
  ⟨130,131,7,.progression 12,6562721055,54793455⟩,
  ⟨131,132,7,.progression 11,2074446470,16806765⟩,
  ⟨132,133,7,.progression 11,4010228962,31790009⟩,
  ⟨133,134,7,.progression 11,5751808762,44356035⟩,
  ⟨134,135,7,.progression 11,3706973300,28021949⟩,
  ⟨135,136,7,.progression 11,1786009030,13222462⟩,
  ⟨136,137,7,.progression 11,6727382245,48295787⟩,
  ⟨137,138,7,.progression 11,1589111585,11111791⟩,
  ⟨138,139,7,.progression 11,4590652902,31596521⟩,
  ⟨139,140,6,.progression 11,4402269069,29836269⟩,
  ⟨140,141,6,.progression 11,4192318802,27984018⟩,
  ⟨141,142,6,.progression 11,4015073018,26498633⟩,
  ⟨142,143,6,.progression 11,3823176262,24972605⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 63040217660 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4871275045,31591863⟩,
  ⟨144,145,6,.progression 11,5798091645,37414223⟩,
  ⟨145,146,6,.progression 10,3298652659,21070646⟩,
  ⟨146,147,6,.progression 10,3186520960,20082423⟩,
  ⟨147,148,6,.progression 10,3044952773,18888145⟩,
  ⟨148,149,6,.progression 10,2902923267,17752358⟩,
  ⟨149,150,6,.progression 10,4650553664,28158984⟩,
  ⟨150,151,6,.progression 10,5322053354,31920770⟩,
  ⟨151,152,6,.progression 10,4216766701,25111048⟩,
  ⟨152,153,6,.progression 10,4054118426,24058834⟩,
  ⟨153,154,6,.progression 10,3095556964,18340416⟩,
  ⟨154,155,6,.progression 10,4429789900,26273715⟩,
  ⟨155,156,6,.progression 10,2843822682,16914797⟩,
  ⟨156,157,6,.progression 10,4728040546,28311903⟩,
  ⟨157,158,6,.progression 10,3240990312,19558316⟩,
  ⟨158,159,6,.progression 10,3742023921,22788993⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 63814370253 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3572365555,22049339⟩,
  ⟨160,161,6,.progression 10,3986227436,24982318⟩,
  ⟨161,162,6,.progression 10,4900820762,31261112⟩,
  ⟨162,163,6,.progression 10,4163316583,27097860⟩,
  ⟨163,192,6,.progression 10,2999395007,19912008⟩,
  ⟨192,193,6,.progression 10,3824796404,26006137⟩,
  ⟨193,194,6,.progression 10,3671059383,25561391⟩,
  ⟨194,195,5,.progression 10,3987174181,28376023⟩,
  ⟨195,196,5,.progression 10,2526027459,18602477⟩,
  ⟨196,197,5,.progression 10,5624752214,42821666⟩,
  ⟨197,198,5,.progression 10,3458636577,27218169⟩,
  ⟨198,199,5,.progression 10,4790988483,38949338⟩,
  ⟨199,200,5,.progression 10,3515586702,29689428⟩,
  ⟨200,201,5,.progression 10,3379750134,29496678⟩,
  ⟨201,202,5,.progression 10,3558931969,32247884⟩,
  ⟨202,256,5,.progression 10,3415514742,32093401⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 61831708820 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4467295525,43590408⟩,
  ⟨257,258,4,.progression 10,3152755415,31873991⟩,
  ⟨258,260,4,.progression 10,4098874906,43354069⟩,
  ⟨260,261,4,.progression 10,4445335568,49057044⟩,
  ⟨261,262,4,.progression 10,3256655344,37481018⟩,
  ⟨262,264,4,.progression 10,3354718963,40352541⟩,
  ⟨264,265,4,.progression 10,5288715632,66310849⟩,
  ⟨265,266,4,.progression 10,3297888573,43281705⟩,
  ⟨266,267,4,.progression 10,3793358157,52002859⟩,
  ⟨267,269,4,.progression 10,3027918454,43409499⟩,
  ⟨269,270,4,.progression 10,4078163619,60887487⟩,
  ⟨270,271,3,.progression 10,4080262259,63946613⟩,
  ⟨271,273,3,.progression 9,3915379256,63949271⟩,
  ⟨273,274,3,.progression 9,4079290266,69777939⟩,
  ⟨274,275,3,.progression 9,3741775997,66919284⟩,
  ⟨275,277,3,.progression 9,3743551738,69908541⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 62668042790 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 9,3730704247,72940306⟩,
  ⟨278,279,1,.geometry,3716877620,69119900⟩,
  ⟨279,281,1,.geometry,4097275337,72004173⟩,
  ⟨281,282,1,.geometry,3407406775,56866826⟩,
  ⟨282,283,1,.geometry,4012810204,63336896⟩,
  ⟨283,284,1,.geometry,3729160865,55811952⟩,
  ⟨284,286,1,.geometry,3812481641,54150645⟩,
  ⟨286,287,1,.geometry,4201650747,56344633⟩,
  ⟨287,288,1,.geometry,3600194851,45584259⟩,
  ⟨288,290,1,.geometry,4067240153,48764015⟩,
  ⟨290,291,1,.geometry,3223047069,36577723⟩,
  ⟨291,320,1,.geometry,4313175508,46263969⟩,
  ⟨320,322,1,.geometry,3597802945,36401080⟩,
  ⟨322,323,0,.geometry,3623540336,34808868⟩,
  ⟨323,325,0,.geometry,4295192305,39077796⟩,
  ⟨325,326,0,.geometry,4182217151,35916106⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 62434746901 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,0,.geometry,3932810474,31991771⟩,
  ⟨327,328,0,.geometry,3699098990,28506358⟩,
  ⟨328,330,0,.geometry,3757763401,27430949⟩,
  ⟨330,331,0,.geometry,3801353355,26228627⟩,
  ⟨331,332,0,.geometry,3707967779,24172592⟩,
  ⟨332,334,0,.geometry,4235652424,26127248⟩,
  ⟨334,335,0,.geometry,3948924989,23027777⟩,
  ⟨335,336,0,.geometry,3848099598,21196000⟩,
  ⟨336,340,0,.geometry,3748925763,19486768⟩,
  ⟨340,341,0,.geometry,4284408581,21045174⟩,
  ⟨341,345,0,.geometry,4118713347,19090756⟩,
  ⟨345,349,12,.geometry,3710659934,16234004⟩,
  ⟨349,352,12,.geometry,4019015331,16671131⟩,
  ⟨352,384,12,.geometry,4074768306,16019839⟩,
  ⟨384,389,12,.geometry,3727597528,13836429⟩,
  ⟨389,394,12,.geometry,4108418214,14464958⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 63069708395 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,12,.geometry,4167638063,13855903⟩,
  ⟨398,402,12,.geometry,4184628257,13158652⟩,
  ⟨402,407,12,.geometry,4120076449,12237986⟩,
  ⟨407,411,12,.geometry,3822037061,10748995⟩,
  ⟨411,418,12,.geometry,4096849615,10875551⟩,
  ⟨418,452,12,.geometry,3907402343,9810758⟩,
  ⟨452,458,12,.geometry,4332000252,10260196⟩,
  ⟨458,463,12,.geometry,3928504513,8777386⟩,
  ⟨463,470,12,.geometry,4032701397,8503207⟩,
  ⟨470,475,12,.geometry,4555005499,9047716⟩,
  ⟨475,482,12,.geometry,4122753764,7717513⟩,
  ⟨482,516,12,.geometry,4218981272,7434673⟩,
  ⟨516,522,12,.geometry,4138995721,6873922⟩,
  ⟨522,528,12,.geometry,4200262255,6568771⟩,
  ⟨528,533,12,.geometry,4654671976,6840893⟩,
  ⟨533,540,12,.geometry,4121486885,5694937⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 66752402381 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,4251767536,5524461⟩,
  ⟨546,581,12,.geometry,4490035367,5479176⟩,
  ⟨581,589,12,.geometry,4533901613,5193989⟩,
  ⟨589,596,12,.geometry,4477081272,4810881⟩,
  ⟨596,604,12,.geometry,4695890019,4731042⟩,
  ⟨604,611,11,.geometry,4664851848,4415578⟩,
  ⟨611,647,11,.geometry,4499044826,4014645⟩,
  ⟨647,654,11,.geometry,4606063368,3878185⟩,
  ⟨654,662,11,.geometry,4559835807,3622140⟩,
  ⟨662,674,11,.geometry,4872665865,3646275⟩,
  ⟨674,714,11,.geometry,4118333630,2912209⟩,
  ⟨714,716,11,.off,601837495,0⟩,
  ⟨716,728,11,.off,4870039908,0⟩,
  ⟨728,769,11,.off,4817489404,0⟩,
  ⟨769,782,11,.off,4788083287,0⟩,
  ⟨782,795,11,.off,5035702701,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 69930852527 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,11,.off,4923571552,0⟩,
  ⟨837,852,11,.off,4990515273,0⟩,
  ⟨852,866,11,.off,5048861546,0⟩,
  ⟨866,910,11,.off,5079488130,0⟩,
  ⟨910,924,11,.off,5116304900,0⟩,
  ⟨924,968,11,.off,5344356449,0⟩,
  ⟨968,981,11,.off,5305436940,0⟩,
  ⟨981,994,11,.off,5145918841,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 138166 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 138166 40954453631 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 150070455378 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68540996258) (y := 81529459120) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 237000125452 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86929670074) (y := 150070455378) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 125646079073 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 63814370253) (y := 61831708820) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 188686296733 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 63040217660) (y := 125646079073) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 425686422185 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 237000125452) (y := 188686296733) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 125504455296 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 62434746901) (y := 63069708395) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 188172498086 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 62668042790) (y := 125504455296) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_138166 (atoms : Atoms) : Ideal.Paid params 45110 138166 110885306158 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 138166)
    (x := 69930852527) (y := 40954453631) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_138166 (atoms : Atoms) : Ideal.Paid params 20670 138166 177637708539 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 138166)
    (x := 66752402381) (y := 110885306158) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_138166 atoms)

private theorem M1996_138166 (atoms : Atoms) : Ideal.Paid params 1996 138166 365810206625 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 138166)
    (x := 188172498086) (y := 177637708539) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_138166 atoms)

private theorem M29_138166 (atoms : Atoms) : Ideal.Paid params 29 138166 791496628810 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 138166)
    (x := 425686422185) (y := 365810206625) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_138166 atoms)

private theorem budget : ticks 208321863366 ≤ params.sharpMainLo - ticks 791496628810 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 208321863366 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 791496628810) (amount := 208321863366)
    valid logRange (M29_138166 atoms) budget

end Ideal.G169
