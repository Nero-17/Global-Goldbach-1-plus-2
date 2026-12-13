import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G432 and Blocks.VerifiedGroups.V432. -/
namespace Ideal.G432

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨6048000000000000,6084288000000000,29,421806⟩
def heads : Array DesignQuote := #[
  ⟨1,4,5818931903956456881,1941611118769728198,6501587484459929027081121⟩,
  ⟨1,5,11273396187305909627,3075491627762548472,6039464844633120346234669⟩,
  ⟨2,5,14509891967668420262,3478082909607190276,5927918000536994112926905⟩,
  ⟨2,6,26441358934433855961,5464603340671297030,5578338158771455649614179⟩,
  ⟨2,7,42643411488811567681,8017745520470860881,5297479140600852097892844⟩,
  ⟨2,8,63829572870853208080,11184850987111174504,5089415303155317938687290⟩,
  ⟨3,8,96302426808051552339,14585199187666371466,5021796065006678646012494⟩,
  ⟨4,8,142508044350427054382,18812832321383047803,5005687264131054355691060⟩,
  ⟨5,8,193343800603569051705,22908526856547359029,5000933847479230794612604⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17887250887,637725168⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16696718406,559458441⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13918859591,396436522⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12529964251,324917149⟩,
  ⟨22,24,8,.progression 5,11934731560,296503046⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10899558602,250305636⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86332429259 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9645435710,199846127⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8650814434,164152320⟩,
  ⟨35,66,8,.progression 5,8365803040,154672589⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 4,7607735321,130836029⟩,
  ⟨70,72,7,.progression 4,7173137545,117640212⟩,
  ⟨72,75,7,.progression 4,6975896602,111943908⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6440969693,97238614⟩,
  ⟨79,80,7,.progression 4,6128799242,89212810⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5710883503,78747924⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67843765623 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5237027864,67523572⟩,
  ⟨84,85,7,.progression 3,9960847541,123737677⟩,
  ⟨85,86,7,.progression 2,9405651658,112087271⟩,
  ⟨86,87,7,.progression 2,4493855610,51608247⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7870876850,81441793⟩,
  ⟨90,91,7,.progression 1,3704905848,36578622⟩,
  ⟨91,92,7,.progression 1,3650778832,35637040⟩,
  ⟨92,93,7,.progression 1,6767827752,62480364⟩,
  ⟨93,94,7,.progression 1,3233153246,28902143⟩,
  ⟨94,95,7,.progression 1,3114659582,27143665⟩,
  ⟨95,96,7,.progression 0,5974108180,50458017⟩,
  ⟨96,97,7,.progression 0,5641956740,45566661⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10421877087,79329978⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80280021840 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2408352303,17335980⟩,
  ⟨129,130,7,.progression 0,6740682334,46345785⟩,
  ⟨130,131,6,.progression 12,6420948857,42765816⟩,
  ⟨131,132,6,.progression 12,2026971213,12941688⟩,
  ⟨132,133,6,.progression 12,3914996346,24350013⟩,
  ⟨133,134,6,.progression 12,5608405050,33723716⟩,
  ⟨134,135,6,.progression 12,3611090666,21178179⟩,
  ⟨135,136,6,.progression 12,1737914303,9924496⟩,
  ⟨136,137,6,.progression 12,6534009265,35820776⟩,
  ⟨137,138,6,.progression 12,1540533705,8141878⟩,
  ⟨138,139,6,.progression 12,4444447196,22953479⟩,
  ⟨139,140,6,.progression 12,4256976416,21461102⟩,
  ⟨140,141,6,.progression 12,4049414305,19887993⟩,
  ⟨141,142,6,.progression 12,3874167559,18623971⟩,
  ⟨142,143,6,.progression 12,3684416918,17322541⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61206103849 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 12,4688769028,21639082⟩,
  ⟨144,145,6,.progression 11,5573150584,25058439⟩,
  ⟨145,146,6,.progression 11,3165642243,13761738⟩,
  ⟨146,147,6,.progression 11,3054711467,13007814⟩,
  ⟨147,148,6,.progression 11,2914645790,12095359⟩,
  ⟨148,149,6,.progression 11,2774104383,11225858⟩,
  ⟨149,150,6,.progression 11,4437796362,17614121⟩,
  ⟨150,151,6,.progression 11,5069384602,19699185⟩,
  ⟨151,152,6,.progression 11,4008401760,15267435⟩,
  ⟨152,153,6,.progression 11,3847360342,14453747⟩,
  ⟨153,154,6,.progression 11,2931586730,10859676⟩,
  ⟨154,155,6,.progression 11,4185871291,15326360⟩,
  ⟨155,156,6,.progression 11,2682233913,9747796⟩,
  ⟨156,157,6,.progression 11,4447540362,16046517⟩,
  ⟨157,158,6,.progression 11,3041851982,10937282⟩,
  ⟨158,159,6,.progression 10,3504346770,12515293⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60566653311 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3336138018,11699902⟩,
  ⟨160,161,6,.progression 10,3712134759,12822712⟩,
  ⟨161,162,6,.progression 10,4550220752,15516647⟩,
  ⟨162,163,6,.progression 10,3853171993,13002595⟩,
  ⟨163,192,6,.progression 10,2767709723,9273504⟩,
  ⟨192,193,5,.progression 10,3517104107,11721750⟩,
  ⟨193,194,5,.progression 10,3362238506,11184680⟩,
  ⟨194,195,5,.progression 10,3640844458,12114123⟩,
  ⟨195,196,5,.progression 10,2299745926,7677912⟩,
  ⟨196,197,5,.progression 10,5106084846,17151766⟩,
  ⟨197,198,5,.progression 10,3130613932,10605971⟩,
  ⟨198,199,5,.progression 10,4324168237,14803329⟩,
  ⟨199,200,5,.progression 10,3162244434,10984325⟩,
  ⟨200,201,5,.progression 10,3030970382,10681195⟩,
  ⟨201,202,5,.progression 10,3180564451,11415579⟩,
  ⟨202,256,5,.progression 10,3041881914,11132743⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56207625171 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3964017954,14829106⟩,
  ⟨257,258,5,.progression 10,2788015554,10661429⟩,
  ⟨258,260,5,.progression 10,3618488392,14232031⟩,
  ⟨260,261,5,.progression 10,3917829497,15846211⟩,
  ⟨261,262,5,.progression 10,2865326014,11930283⟩,
  ⟨262,264,5,.progression 10,2946142723,12663304⟩,
  ⟨264,265,5,.progression 10,4636217821,20556021⟩,
  ⟨265,266,5,.progression 10,2885051014,13252138⟩,
  ⟨266,267,5,.progression 10,3311704349,15751213⟩,
  ⟨267,269,5,.progression 10,2637676680,13015396⟩,
  ⟨269,270,5,.progression 10,3545245660,18101970⟩,
  ⟨270,271,5,.progression 10,3545493584,18843271⟩,
  ⟨271,273,5,.progression 10,3403950328,18755218⟩,
  ⟨273,274,5,.progression 10,3548551644,20372836⟩,
  ⟨274,275,5,.progression 10,3256869684,19461217⟩,
  ⟨275,277,5,.progression 10,3260342563,20259396⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 54389454501 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3248575570,21066209⟩,
  ⟨278,279,4,.progression 10,3233811632,21885624⟩,
  ⟨279,281,4,.progression 10,3563113071,25240201⟩,
  ⟨281,282,4,.progression 10,2961870156,21876308⟩,
  ⟨282,283,4,.progression 10,3486375397,26939896⟩,
  ⟨283,284,4,.progression 10,3238334801,26123208⟩,
  ⟨284,286,4,.progression 10,3309014853,27845026⟩,
  ⟨286,287,4,.progression 10,3644684291,32121950⟩,
  ⟨287,288,4,.progression 10,3121081052,28802362⟩,
  ⟨288,290,4,.progression 9,3523883451,33919438⟩,
  ⟨290,291,3,.progression 9,2790433325,27983310⟩,
  ⟨291,320,3,.progression 9,3722725555,39025562⟩,
  ⟨320,322,3,.progression 9,3095029931,33967503⟩,
  ⟨322,323,3,.progression 9,3116880763,35711244⟩,
  ⟨323,325,3,.geometry,3694862496,42093201⟩,
  ⟨325,326,3,.geometry,3597928309,38687541⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 53831893236 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3383586030,34460386⟩,
  ⟨327,328,3,.geometry,3182718002,30706024⟩,
  ⟨328,330,3,.geometry,3233399892,29547630⟩,
  ⟨330,331,3,.geometry,3271122083,28252531⟩,
  ⟨331,332,2,.geometry,3185471354,26037843⟩,
  ⟨332,334,2,.geometry,3628541097,28143326⟩,
  ⟨334,335,2,.geometry,3372886737,24804687⟩,
  ⟨335,336,2,.geometry,3276546157,22831561⟩,
  ⟨336,340,2,.geometry,3181671402,20990437⟩,
  ⟨340,341,2,.geometry,3624156125,22669093⟩,
  ⟨341,345,1,.geometry,3471309794,20563863⟩,
  ⟨345,349,1,.geometry,3118380120,17486673⟩,
  ⟨349,352,1,.geometry,3376995806,17957528⟩,
  ⟨352,384,1,.geometry,3423283303,17255977⟩,
  ⟨384,389,1,.geometry,3131042597,14904088⟩,
  ⟨389,394,1,.geometry,3450304405,15581113⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 53683607664 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3499330377,14925059⟩,
  ⟨398,402,1,.geometry,3512872404,14174003⟩,
  ⟨402,407,1,.geometry,3457919961,13182294⟩,
  ⟨407,411,1,.geometry,3207070545,11578407⟩,
  ⟨411,418,1,.geometry,3436827136,11714725⟩,
  ⟨418,452,1,.geometry,3277096114,10567768⟩,
  ⟨452,458,0,.geometry,3621108719,11051882⟩,
  ⟨458,463,0,.geometry,3271299418,9454654⟩,
  ⟨463,470,0,.geometry,3344947243,9159315⟩,
  ⟨470,475,0,.geometry,3762492247,9745834⟩,
  ⟨475,482,0,.geometry,3390990983,8312990⟩,
  ⟨482,516,0,.geometry,3454706910,8008322⟩,
  ⟨516,522,0,.geometry,3374014345,7404301⟩,
  ⟨522,528,0,.geometry,3407984379,7075600⟩,
  ⟨528,533,0,.geometry,3758000922,7368714⟩,
  ⟨533,540,0,.geometry,3310784537,6134335⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 55247304443 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3397900132,5950700⟩,
  ⟨546,581,0,.geometry,3569099345,5901916⟩,
  ⟨581,589,0,.geometry,3584122995,5594720⟩,
  ⟨589,596,0,.geometry,3519058756,5182049⟩,
  ⟨596,604,12,.geometry,3664116188,5096044⟩,
  ⟨604,611,12,.geometry,3607632547,4756235⟩,
  ⟨611,647,12,.geometry,3467130591,4324364⟩,
  ⟨647,654,12,.geometry,3536896396,4177369⟩,
  ⟨654,662,12,.geometry,3488468818,3901565⟩,
  ⟨662,674,12,.geometry,3713271553,3927554⟩,
  ⟨674,716,12,.geometry,3582919729,3582721⟩,
  ⟨716,728,12,.geometry,3680823705,3478355⟩,
  ⟨728,769,12,.geometry,3625570559,3239221⟩,
  ⟨769,782,12,.geometry,3587297083,3026322⟩,
  ⟨782,795,12,.geometry,3755543275,2992233⟩,
  ⟨795,837,12,.geometry,3654691429,2750063⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 57502424532 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3686331949,2617481⟩,
  ⟨852,866,12,.geometry,3710605799,2484265⟩,
  ⟨866,910,12,.geometry,3713844456,2344250⟩,
  ⟨910,924,12,.geometry,3720948232,2213627⟩,
  ⟨924,968,12,.geometry,3865765246,2167080⟩,
  ⟨968,981,12,.geometry,3816104218,2013684⟩,
  ⟨981,1024,12,.geometry,3897849456,1935302⟩,
  ⟨1024,1037,12,.geometry,3799589717,1775778⟩,
  ⟨1037,1051,12,.geometry,4023578663,1767170⟩,
  ⟨1051,1097,12,.geometry,3890018469,1605909⟩,
  ⟨1097,1155,12,.geometry,3900618840,1512932⟩,
  ⟨1155,1182,12,.geometry,4073623352,1482338⟩,
  ⟨1182,1227,12,.geometry,2651722037,915013⟩,
  ⟨1227,1238,12,.off,1425386606,0⟩,
  ⟨1238,1291,12,.off,4150839490,0⟩,
  ⟨1291,1345,11,.off,4123572798,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 58475234157 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4270615762,0⟩,
  ⟨1372,1377,11,.off,4197450834,0⟩,
  ⟨1377,1410,11,.off,4194392597,0⟩,
  ⟨1410,1415,11,.off,4321994454,0⟩,
  ⟨1415,1420,11,.off,4241096674,0⟩,
  ⟨1420,1425,11,.off,4384846819,0⟩,
  ⟨1425,1429,11,.off,4315389104,0⟩,
  ⟨1429,1433,11,.off,4339090763,0⟩,
  ⟨1433,1439,11,.off,4518140856,0⟩,
  ⟨1439,1443,11,.off,4570611006,0⟩,
  ⟨1443,1476,11,.off,4552582617,0⟩,
  ⟨1476,1480,11,.off,4581118651,0⟩,
  ⟨1480,1485,11,.off,4575025709,0⟩,
  ⟨1485,1490,11,.off,4657403170,0⟩,
  ⟨1490,1493,11,.off,3928937678,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 421806 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 421806 65648696694 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148123787463 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67843765623) (y := 80280021840) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234456216722 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86332429259) (y := 148123787463) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 116774278482 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60566653311) (y := 56207625171) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 177980382331 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61206103849) (y := 116774278482) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 412436599053 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234456216722) (y := 177980382331) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 107515500900 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 53831893236) (y := 53683607664) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 161904955401 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 54389454501) (y := 107515500900) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 112749728975 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 55247304443) (y := 57502424532) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_421806 (atoms : Atoms) : Ideal.Paid params 98458 421806 124123930851 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 421806)
    (x := 58475234157) (y := 65648696694) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_421806 (atoms : Atoms) : Ideal.Paid params 20670 421806 236873659826 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 421806)
    (x := 112749728975) (y := 124123930851) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_421806 atoms)

private theorem M1996_421806 (atoms : Atoms) : Ideal.Paid params 1996 421806 398778615227 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 421806)
    (x := 161904955401) (y := 236873659826) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_421806 atoms)

private theorem M29_421806 (atoms : Atoms) : Ideal.Paid params 29 421806 811215214280 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 421806)
    (x := 412436599053) (y := 398778615227) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_421806 atoms)

private theorem budget : ticks 188735358196 ≤ params.sharpMainLo - ticks 811215214280 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 188735358196 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 811215214280) (amount := 188735358196)
    valid logRange (M29_421806 atoms) budget

end Ideal.G432
