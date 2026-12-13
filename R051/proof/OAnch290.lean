import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G290 and Blocks.VerifiedGroups.V290. -/
namespace Ideal.G290

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1843425820758990,1865546930608097,29,237032⟩
def heads : Array DesignQuote := #[
  ⟨1,4,10539903370782960840,3516861834373123318,6501587632826522674540437⟩,
  ⟨1,5,20419641363735589002,5570672223213070663,6039464982454049249144181⟩,
  ⟨1,6,34989723965963437053,8332931813596685237,5752630233946996778208573⟩,
  ⟨2,5,26281943948329704941,6299890293857366574,5927918135812417732669222⟩,
  ⟨2,6,47893554872902408816,9898096865541285559,5578338286069447533716450⟩,
  ⟨2,7,77240530612250753185,14522631718614605197,5297479261489625322592001⟩,
  ⟨2,8,115615285091886629017,20259245108076133300,5089415419296062640076210⟩,
  ⟨3,8,174433747960188537540,26418333658047587923,5021796179604348513273682⟩,
  ⟨4,8,258126523542361080315,34075892617186792348,5005687378361120477040319⟩,
  ⟨5,8,350205920100331603655,41494469723964385602,5000933961600823679463261⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,9,.progression 6,17908972427,651736962⟩,
  ⟨10,11,10,.geometry,0,0⟩,
  ⟨11,12,9,.progression 6,16718574641,572492597⟩,
  ⟨12,13,10,.geometry,0,0⟩,
  ⟨13,14,10,.geometry,0,0⟩,
  ⟨14,15,10,.geometry,0,0⟩,
  ⟨15,16,10,.geometry,0,0⟩,
  ⟨16,17,10,.geometry,0,0⟩,
  ⟨17,18,9,.progression 6,13941070928,408077461⟩,
  ⟨18,19,10,.geometry,0,0⟩,
  ⟨19,20,10,.geometry,0,0⟩,
  ⟨20,22,8,.progression 6,12552370090,336751715⟩,
  ⟨22,24,8,.progression 6,11956628330,308426983⟩,
  ⟨24,25,10,.geometry,0,0⟩,
  ⟨25,27,8,.progression 6,10920577023,262396230⟩,
  ⟨27,28,10,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86538075387 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,10,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9665404093,211361742⟩,
  ⟨31,32,10,.geometry,0,0⟩,
  ⟨32,33,10,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8669963636,174272218⟩,
  ⟨35,66,8,.progression 5,8384721569,164424900⟩,
  ⟨66,67,10,.geometry,0,0⟩,
  ⟨67,70,8,.progression 4,7626043018,139286219⟩,
  ⟨70,72,8,.progression 4,7191112917,125407970⟩,
  ⟨72,75,8,.progression 4,6993917456,119418027⟩,
  ⟨75,76,10,.geometry,0,0⟩,
  ⟨76,79,8,.progression 4,6459116383,103956590⟩,
  ⟨79,80,8,.progression 3,6147024585,95338891⟩,
  ⟨80,81,10,.geometry,0,0⟩,
  ⟨81,82,8,.progression 3,5729221322,83941215⟩,
  ⟨82,83,10,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68083932751 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,8,.progression 1,5255501789,71969922⟩,
  ⟨84,85,8,.progression 1,9997954102,131688423⟩,
  ⟨85,86,8,.progression 1,9442937171,119102907⟩,
  ⟨86,87,8,.progression 1,4512569707,55051253⟩,
  ⟨87,88,10,.geometry,0,0⟩,
  ⟨88,89,10,.geometry,0,0⟩,
  ⟨89,90,8,.progression 0,7908722602,87753270⟩,
  ⟨90,91,7,.progression 0,3723660490,39419914⟩,
  ⟨91,92,7,.progression 0,3669371277,38406910⟩,
  ⟨92,93,7,.progression 0,6803411607,67353556⟩,
  ⟨93,94,7,.progression 0,3250495319,31161743⟩,
  ⟨94,95,7,.progression 0,3131649442,29270277⟩,
  ⟨95,96,7,.progression 0,6007331858,54628885⟩,
  ⟨96,97,7,.progression 13,5674199476,49706318⟩,
  ⟨97,98,10,.geometry,0,0⟩,
  ⟨98,99,7,.progression 13,10483836258,86390056⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80723544532 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,10,.geometry,0,0⟩,
  ⟨128,129,7,.progression 13,2423268893,18842971⟩,
  ⟨129,130,7,.progression 13,6784033903,50281159⟩,
  ⟨130,131,7,.progression 13,6463728824,46395175⟩,
  ⟨131,132,7,.progression 13,2041296941,14161730⟩,
  ⟨132,133,7,.progression 13,3943732926,26803321⟩,
  ⟨133,134,7,.progression 13,5651677329,37429771⟩,
  ⟨134,135,7,.progression 13,3640023390,23662028⟩,
  ⟨135,136,7,.progression 13,1752426957,11173627⟩,
  ⟨136,137,7,.progression 13,6592359844,40864214⟩,
  ⟨137,138,7,.progression 13,1555192151,9413807⟩,
  ⟨138,139,7,.progression 12,4488564981,26644878⟩,
  ⟨139,140,7,.progression 12,4301251190,24850607⟩,
  ⟨140,141,7,.progression 12,4093870853,22958912⟩,
  ⟨141,142,7,.progression 12,3918785316,21438572⟩,
  ⟨142,143,7,.progression 12,3729217435,19872869⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61774224574 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,7,.progression 12,4748729601,24743050⟩,
  ⟨144,145,7,.progression 12,5648406992,28786816⟩,
  ⟨145,146,7,.progression 12,3210995390,16017483⟩,
  ⟨146,147,7,.progression 12,3100195470,15275817⟩,
  ⟨147,148,7,.progression 12,2960301195,14379453⟩,
  ⟨148,149,7,.progression 12,2819940495,13526923⟩,
  ⟨149,150,7,.progression 12,4514440078,21472706⟩,
  ⟨150,151,7,.progression 12,5161717604,24363360⟩,
  ⟨151,152,7,.progression 12,4085666510,19184378⟩,
  ⟨152,153,7,.progression 11,3924876093,18326430⟩,
  ⟨153,154,6,.progression 11,2992616989,13719906⟩,
  ⟨154,155,6,.progression 11,4274736525,19290370⟩,
  ⟨155,156,6,.progression 11,2740108549,12231043⟩,
  ⟨156,157,6,.progression 11,4545718175,20048062⟩,
  ⟨157,158,6,.progression 11,3110285494,13616793⟩,
  ⟨158,159,6,.progression 11,3584642480,15615398⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61713975628 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 11,3414337461,14822861⟩,
  ⟨160,161,6,.progression 11,3801133281,16491893⟩,
  ⟨161,162,6,.progression 11,4661897609,20267565⟩,
  ⟨162,163,6,.progression 11,3950085246,17255863⟩,
  ⟨163,192,6,.progression 11,2838898984,12483689⟩,
  ⟨192,193,6,.progression 11,3609950707,16032087⟩,
  ⟨193,194,6,.progression 11,3455425658,15522876⟩,
  ⟨194,195,6,.progression 11,3746005105,17021177⟩,
  ⟨195,196,6,.progression 11,2370160081,10974417⟩,
  ⟨196,197,6,.progression 11,5271045368,24897699⟩,
  ⟨197,198,6,.progression 11,3237065962,15618728⟩,
  ⟨198,199,6,.progression 11,4478487579,22089426⟩,
  ⟨199,200,6,.progression 11,3281435358,16628620⟩,
  ⟨200,201,6,.progression 11,3150568247,16358797⟩,
  ⟨201,202,6,.progression 11,3312620666,17701760⟩,
  ⟨202,256,6,.progression 11,3174411205,17457655⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 58025153630 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,6,.progression 11,4145397856,23507875⟩,
  ⟨257,258,6,.progression 11,2921473222,17062354⟩,
  ⟨258,260,6,.progression 11,3801197561,23019653⟩,
  ⟨260,261,6,.progression 11,4125658371,25867632⟩,
  ⟨261,262,6,.progression 11,3024822176,19640258⟩,
  ⟨262,264,5,.progression 11,3113420666,21018575⟩,
  ⟨264,265,5,.progression 11,4903007222,34362613⟩,
  ⟨265,266,5,.progression 11,3053600688,22313608⟩,
  ⟨266,267,5,.progression 11,3508069877,26690205⟩,
  ⟨267,269,5,.progression 11,2796539506,22186865⟩,
  ⟨269,270,5,.progression 11,3761896849,31012568⟩,
  ⟨270,271,5,.progression 11,3765897762,32453277⟩,
  ⟨271,273,5,.progression 11,3618857107,32439845⟩,
  ⟨273,274,5,.progression 11,3776609561,35392757⟩,
  ⟨274,275,5,.progression 11,3469869694,33939030⟩,
  ⟨275,277,4,.progression 11,3473267780,35451067⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 57695944080 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 11,3458842614,36983864⟩,
  ⟨278,279,4,.progression 11,3445000233,38533432⟩,
  ⟨279,281,4,.progression 11,3798097673,44563381⟩,
  ⟨281,282,4,.progression 10,3159010799,38650372⟩,
  ⟨282,283,4,.progression 10,3720812974,47572427⟩,
  ⟨283,284,4,.progression 10,3458285910,46110722⟩,
  ⟨284,286,4,.progression 10,3536049931,49132006⟩,
  ⟨286,287,4,.progression 10,3897614419,56658857⟩,
  ⟨287,288,2,.geometry,3339589862,47504635⟩,
  ⟨288,290,3,.geometry,3763032454,50818348⟩,
  ⟨290,291,3,.geometry,2973761391,38118671⟩,
  ⟨291,320,3,.geometry,3967920538,48212978⟩,
  ⟨320,322,3,.geometry,3299435160,37934585⟩,
  ⟨322,323,3,.geometry,3323274596,36275295⟩,
  ⟨323,325,3,.geometry,3940237493,40724063⟩,
  ⟨325,326,1,.geometry,3835115786,37429176⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 57611304645 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3604104647,33339516⟩,
  ⟨327,328,1,.geometry,3387685573,29707269⟩,
  ⟨328,330,1,.geometry,3439048418,28586554⟩,
  ⟨330,331,1,.geometry,3476367120,27333581⟩,
  ⟨331,332,1,.geometry,3388346998,25190928⟩,
  ⟨332,334,1,.geometry,3867533445,27227928⟩,
  ⟨334,335,1,.geometry,3602778386,23997883⟩,
  ⟨335,336,1,.geometry,3507782709,22088935⟩,
  ⟨336,340,1,.geometry,3414307012,20307696⟩,
  ⟨340,341,1,.geometry,3898463735,21931752⟩,
  ⟨341,345,0,.geometry,3740170470,19894998⟩,
  ⟨345,349,0,.geometry,3360116414,16917898⟩,
  ⟨349,352,0,.geometry,3639012370,17373438⟩,
  ⟨352,384,0,.geometry,3689140381,16694707⟩,
  ⟨384,389,0,.geometry,3374460516,14419315⟩,
  ⟨389,394,0,.geometry,3718815701,15074320⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 57468220613 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3771971634,14439606⟩,
  ⟨398,402,0,.geometry,3786890326,13712979⟩,
  ⟨402,407,0,.geometry,3727990269,12753527⟩,
  ⟨407,411,0,.geometry,3457863867,11201808⟩,
  ⟨411,418,0,.geometry,3705959479,11333693⟩,
  ⟨418,452,0,.geometry,3534076985,10224042⟩,
  ⟨452,458,0,.geometry,3917488795,10692410⟩,
  ⟨458,463,0,.geometry,3552017806,9147134⟩,
  ⟨463,470,0,.geometry,3645609737,8861402⟩,
  ⟨470,475,13,.geometry,4103475066,9428845⟩,
  ⟨475,482,13,.geometry,3696439066,8042606⟩,
  ⟨482,516,13,.geometry,3763899363,7747847⟩,
  ⟨516,522,13,.geometry,3674017836,7163473⟩,
  ⟨522,528,13,.geometry,3708937944,6845464⟩,
  ⟨528,533,13,.geometry,4087439026,7129045⟩,
  ⟨533,540,13,.geometry,3598840957,5934816⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 59887576853 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,13,.geometry,3691251128,5757154⟩,
  ⟨546,581,13,.geometry,3874721825,5709958⟩,
  ⟨581,589,13,.geometry,3888435842,5412755⟩,
  ⟨589,596,13,.geometry,3815205699,5013506⟩,
  ⟨596,604,13,.geometry,3975455543,4930300⟩,
  ⟨604,611,13,.geometry,3928629518,4601544⟩,
  ⟨611,647,13,.geometry,3790563603,4183720⟩,
  ⟨647,654,13,.geometry,3882347315,4041508⟩,
  ⟨654,662,13,.geometry,3845018610,3774674⟩,
  ⟨662,674,13,.geometry,4110633229,3799819⟩,
  ⟨674,716,13,.geometry,3984227896,3466203⟩,
  ⟨716,728,13,.geometry,4112204078,3365232⟩,
  ⟨728,769,13,.geometry,4069743084,3133877⟩,
  ⟨769,782,13,.geometry,4046874248,2927904⟩,
  ⟨782,795,13,.geometry,4258257764,2894925⟩,
  ⟨795,837,13,.geometry,4165513885,2660632⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 63504756978 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,13,.geometry,4224310048,2532363⟩,
  ⟨852,866,13,.geometry,4275933765,2403481⟩,
  ⟨866,910,13,.geometry,4304143079,2268021⟩,
  ⟨910,924,12,.geometry,4320640958,2141647⟩,
  ⟨924,961,12,.geometry,2632796872,1245600⟩,
  ⟨961,968,12,.off,1848847644,0⟩,
  ⟨968,981,12,.off,4418863532,0⟩,
  ⟨981,1024,12,.off,4506964658,0⟩,
  ⟨1024,1037,12,.off,4386884830,0⟩,
  ⟨1037,1051,12,.off,4638341272,0⟩,
  ⟨1051,1097,12,.off,4477369512,0⟩,
  ⟨1097,1155,12,.off,4482392728,0⟩,
  ⟨1155,1182,12,.off,4673423468,0⟩,
  ⟨1182,1238,12,.off,4670464945,0⟩,
  ⟨1238,1291,12,.off,4745908758,0⟩,
  ⟨1291,1345,12,.off,4710065335,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 67327942516 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,12,.off,4904768921,0⟩,
  ⟨1372,1377,12,.off,4848170337,0⟩,
  ⟨1377,1410,12,.off,4872243680,0⟩,
  ⟨1410,1411,12,.off,31871090,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 237032 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 237032 14657054028 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148807477283 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68083932751) (y := 80723544532) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235345552670 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86538075387) (y := 148807477283) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 119739129258 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61713975628) (y := 58025153630) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 181513353832 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61774224574) (y := 119739129258) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 416858906502 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235345552670) (y := 181513353832) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 115079525258 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 57611304645) (y := 57468220613) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 172775469338 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 57695944080) (y := 115079525258) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 123392333831 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 59887576853) (y := 63504756978) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_237032 (atoms : Atoms) : Ideal.Paid params 98458 237032 81984996544 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 237032)
    (x := 67327942516) (y := 14657054028) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_237032 (atoms : Atoms) : Ideal.Paid params 20670 237032 205377330375 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 237032)
    (x := 123392333831) (y := 81984996544) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_237032 atoms)

private theorem M1996_237032 (atoms : Atoms) : Ideal.Paid params 1996 237032 378152799713 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 237032)
    (x := 172775469338) (y := 205377330375) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_237032 atoms)

private theorem M29_237032 (atoms : Atoms) : Ideal.Paid params 29 237032 795011706215 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 237032)
    (x := 416858906502) (y := 378152799713) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_237032 atoms)

private theorem budget : ticks 204898938402 ≤ params.sharpMainLo - ticks 795011706215 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 204898938402 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 795011706215) (amount := 204898938402)
    valid logRange (M29_237032 atoms) budget

end Ideal.G290
