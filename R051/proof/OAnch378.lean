import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G378 and Blocks.VerifiedGroups.V378. -/
namespace Ideal.G378

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4463888621392102,4486208064499062,29,343506⟩
def heads : Array DesignQuote := #[
  ⟨1,4,6773179037284235849,2260015771864736870,6501587514449196045825556⟩,
  ⟨1,5,13122121290463438574,3579841255434038585,6039464872490797307274230⟩,
  ⟨2,5,16889369986835087126,4048453449600217621,5927918027880149335899772⟩,
  ⟨2,6,30777478851498298623,6360743208314188070,5578338184502136497038747⟩,
  ⟨2,7,49636507032294759034,9332574971317424741,5297479165036040711970915⟩,
  ⟨2,8,74296988564905280159,13019053811787552975,5089415326630789869261090⟩,
  ⟨3,8,112095066008854297015,16977024843574805359,5021796088170249614968754⟩,
  ⟨4,8,165877942544309545254,21897947198980198084,5005687287220321759254166⟩,
  ⟨5,8,225050253762348902018,26665294355539894907,5000933870546572555928550⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17891641450,640886468⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16701136195,562653029⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13923349157,398789499⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12534495292,327309264⟩,
  ⟨22,24,8,.progression 5,11939281715,298913225⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10904144351,252749501⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86375349146 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9650069330,202335395⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8655490598,166682027⟩,
  ⟨35,66,8,.progression 5,8370492766,157215005⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7611773995,132632778⟩,
  ⟨70,72,7,.progression 4,7176770897,119452481⟩,
  ⟨72,75,7,.progression 4,6979539147,113763735⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6444637674,99079668⟩,
  ⟨79,80,7,.progression 3,6132483121,90700947⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5714590117,79981616⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67897691297 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5240761989,68772969⟩,
  ⟨84,85,7,.progression 2,9968347870,126012407⟩,
  ⟨85,86,7,.progression 2,9413188159,113626486⟩,
  ⟨86,87,7,.progression 2,4497638280,52383103⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7878526592,82788214⟩,
  ⟨90,91,7,.progression 1,3708749679,37257973⟩,
  ⟨91,92,7,.progression 1,3654627566,36317922⟩,
  ⟨92,93,7,.progression 1,6775572884,63857603⟩,
  ⟨93,94,7,.progression 0,3237040250,29518112⟩,
  ⟨94,95,7,.progression 0,3118558490,27617091⟩,
  ⟨95,96,7,.progression 0,5981932679,51301073⟩,
  ⟨96,97,7,.progression 0,5649817205,46417076⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10437699353,81051444⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80379382469 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 0,2412005212,17771441⟩,
  ⟨129,130,6,.progression 12,6750041932,47407359⟩,
  ⟨130,131,6,.progression 12,6429595949,43499417⟩,
  ⟨131,132,6,.progression 12,2029866865,13188295⟩,
  ⟨132,133,6,.progression 12,3920804855,24845899⟩,
  ⟨133,134,6,.progression 12,5617151652,34472819⟩,
  ⟨134,135,6,.progression 12,3616938822,21680238⟩,
  ⟨135,136,6,.progression 12,1740847738,10176982⟩,
  ⟨136,137,6,.progression 12,6545803637,36840203⟩,
  ⟨137,138,6,.progression 12,1543496609,8398972⟩,
  ⟨138,139,6,.progression 12,4453364700,23729251⟩,
  ⟨139,140,6,.progression 12,4265925652,22241826⟩,
  ⟨140,141,6,.progression 12,4058400283,20674460⟩,
  ⟨141,142,6,.progression 12,3883186123,19415527⟩,
  ⟨142,143,6,.progression 11,3693472422,18114461⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61323359601 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4700888827,22381553⟩,
  ⟨144,145,6,.progression 11,5588362121,25812054⟩,
  ⟨145,146,6,.progression 11,3174809450,14217691⟩,
  ⟨146,147,6,.progression 11,3063905124,13466244⟩,
  ⟨147,148,6,.progression 11,2923874092,12557042⟩,
  ⟨148,149,6,.progression 11,2783369212,11690971⟩,
  ⟨149,150,6,.progression 11,4453288315,18394055⟩,
  ⟨150,151,6,.progression 11,5088047823,20641952⟩,
  ⟨151,152,6,.progression 11,4024019243,16059165⟩,
  ⟨152,153,6,.progression 11,3863028559,15250241⟩,
  ⟨153,154,6,.progression 11,2944169522,11501402⟩,
  ⟨154,155,6,.progression 11,4204818770,16295840⟩,
  ⟨155,156,6,.progression 11,2694904889,10397809⟩,
  ⟨156,157,6,.progression 11,4469808274,17192854⟩,
  ⟨157,158,6,.progression 10,3057811689,11568134⟩,
  ⟨158,159,6,.progression 10,3523559433,13141915⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60809234265 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3355424341,12331144⟩,
  ⟨160,161,6,.progression 10,3734718398,13564362⟩,
  ⟨161,162,6,.progression 10,4579364498,16476948⟩,
  ⟨162,163,5,.progression 10,3876562317,13862306⟩,
  ⟨163,192,5,.progression 10,2783559380,9922377⟩,
  ⟨192,193,5,.progression 10,3535871141,12592997⟩,
  ⟨193,194,5,.progression 10,3381074375,12061558⟩,
  ⟨194,195,5,.progression 10,3662100524,13105983⟩,
  ⟨195,196,5,.progression 10,2313978702,8344233⟩,
  ⟨196,197,5,.progression 10,5139428228,18717448⟩,
  ⟨197,198,5,.progression 10,3152131024,11619197⟩,
  ⟨198,199,5,.progression 10,4355360724,16276064⟩,
  ⟨199,200,5,.progression 10,3186336432,12125204⟩,
  ⟨200,201,5,.progression 10,3055144635,11828806⟩,
  ⟨201,202,5,.progression 10,3207256904,12686201⟩,
  ⟨202,256,5,.progression 10,3068669989,12411194⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56594907634 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4000680177,16583341⟩,
  ⟨257,258,5,.progression 10,2814991282,11955245⟩,
  ⟨258,260,5,.progression 10,3655419300,16008269⟩,
  ⟨260,261,5,.progression 10,3959837837,17871835⟩,
  ⟨261,262,5,.progression 10,2897564889,13488696⟩,
  ⟨262,264,5,.progression 10,2980990379,14352151⟩,
  ⟨264,265,5,.progression 10,4693665156,23346740⟩,
  ⟨265,266,5,.progression 10,2922657732,15083728⟩,
  ⟨266,267,5,.progression 10,3356993359,17962306⟩,
  ⟨267,269,5,.progression 10,2675554806,14869221⟩,
  ⟨269,270,5,.progression 10,3598449096,20711583⟩,
  ⟨270,271,5,.progression 10,3601439265,21594255⟩,
  ⟨271,273,5,.progression 10,3460080114,21521285⟩,
  ⟨273,274,4,.progression 10,3607544286,23408805⟩,
  ⟨274,275,4,.progression 10,3307264415,22387610⟩,
  ⟨275,277,4,.progression 10,3307019260,23330081⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 55134626504 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3293671314,24283637⟩,
  ⟨278,279,4,.progression 10,3280876435,25250637⟩,
  ⟨279,281,4,.progression 10,3617620470,29145986⟩,
  ⟨281,282,4,.progression 10,3009268981,25279508⟩,
  ⟨282,283,4,.progression 10,3544922832,31152507⟩,
  ⟨283,284,4,.progression 10,3295245962,30226278⟩,
  ⟨284,286,4,.progression 10,3369799151,32235842⟩,
  ⟨286,287,4,.progression 9,3714931859,37206125⟩,
  ⟨287,288,3,.progression 9,3176285847,33281682⟩,
  ⟨288,290,3,.progression 9,3580588477,39165830⟩,
  ⟨290,291,3,.progression 9,2831023084,32335221⟩,
  ⟨291,320,3,.progression 9,3779505796,45125514⟩,
  ⟨320,322,3,.geometry,3144583455,38881216⟩,
  ⟨322,323,3,.geometry,3169088127,37180520⟩,
  ⟨323,325,3,.geometry,3759728472,41740304⟩,
  ⟨325,326,3,.geometry,3664287512,38363196⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 54772281777 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3448918572,34171480⟩,
  ⟨327,328,2,.geometry,3242227247,30448593⟩,
  ⟨328,330,2,.geometry,3287398919,29299912⟩,
  ⟨330,331,2,.geometry,3318731863,28015671⟩,
  ⟨331,332,2,.geometry,3230290501,25819550⟩,
  ⟨332,334,2,.geometry,3682049281,27907381⟩,
  ⟨334,335,2,.geometry,3425029159,24596732⟩,
  ⟨335,336,1,.geometry,3329259127,22640148⟩,
  ⟨336,340,1,.geometry,3232479955,20814459⟩,
  ⟨340,341,1,.geometry,3681597995,22479042⟩,
  ⟨341,345,1,.geometry,3526451393,20391462⟩,
  ⟨345,349,1,.geometry,3170352109,17340070⟩,
  ⟨349,352,1,.geometry,3435927105,17806978⟩,
  ⟨352,384,1,.geometry,3485823650,17111309⟩,
  ⟨384,389,1,.geometry,3191090422,14779137⟩,
  ⟨389,394,1,.geometry,3519460818,15450486⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54576160526 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3572866999,14799933⟩,
  ⟨398,402,1,.geometry,3590120247,14055173⟩,
  ⟨402,407,1,.geometry,3537524055,13071778⟩,
  ⟨407,411,0,.geometry,3275058688,11481338⟩,
  ⟨411,418,0,.geometry,3500972584,11616513⟩,
  ⟨418,452,0,.geometry,3330009150,10479172⟩,
  ⟨452,458,0,.geometry,3681015871,10959227⟩,
  ⟨458,463,0,.geometry,3328040881,9375389⟩,
  ⟨463,470,0,.geometry,3405719998,9082527⟩,
  ⟨470,475,0,.geometry,3834154613,9664129⟩,
  ⟨475,482,0,.geometry,3458633431,8243298⟩,
  ⟨482,516,0,.geometry,3526894594,7941183⟩,
  ⟨516,522,0,.geometry,3447752832,7342226⟩,
  ⟨522,528,0,.geometry,3485881018,7016281⟩,
  ⟨528,533,0,.geometry,3847908949,7306938⟩,
  ⟨533,540,0,.geometry,3393604249,6082908⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56374676172 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3486698629,5900812⟩,
  ⟨546,581,12,.geometry,3662559426,5852437⟩,
  ⟨581,589,12,.geometry,3665876841,5547818⟩,
  ⟨589,596,12,.geometry,3586988537,5138606⟩,
  ⟨596,604,12,.geometry,3727047052,5053322⟩,
  ⟨604,611,12,.geometry,3672515500,4716362⟩,
  ⟨611,647,12,.geometry,3532505940,4288112⟩,
  ⟨647,654,12,.geometry,3606722213,4142350⟩,
  ⟨654,662,12,.geometry,3560538045,3868857⟩,
  ⟨662,674,12,.geometry,3793590065,3894629⟩,
  ⟨674,716,12,.geometry,3664035944,3552687⟩,
  ⟨716,728,12,.geometry,3768018399,3449196⟩,
  ⟨728,769,12,.geometry,3715350924,3212067⟩,
  ⟨769,782,12,.geometry,3680191181,3000953⟩,
  ⟨782,795,12,.geometry,3857156698,2967150⟩,
  ⟨795,837,12,.geometry,3757943711,2727011⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 58805051474 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3795073187,2595540⟩,
  ⟨852,866,12,.geometry,3824875252,2463441⟩,
  ⟨866,910,12,.geometry,3833161215,2324600⟩,
  ⟨910,924,12,.geometry,3845603462,2195072⟩,
  ⟨924,968,12,.geometry,4000722996,2148916⟩,
  ⟨968,981,12,.geometry,3954927585,1996806⟩,
  ⟨981,1024,12,.geometry,4045528087,1919081⟩,
  ⟨1024,1037,12,.geometry,3949355181,1760894⟩,
  ⟨1037,1051,12,.geometry,4188612361,1752359⟩,
  ⟨1051,1097,12,.geometry,4055889807,1592450⟩,
  ⟨1097,1114,12,.geometry,2365104003,882341⟩,
  ⟨1114,1155,12,.off,1707489913,0⟩,
  ⟨1155,1182,11,.off,4259881514,0⟩,
  ⟨1182,1238,11,.off,4240674619,0⟩,
  ⟨1238,1291,11,.off,4292090998,0⟩,
  ⟨1291,1345,11,.off,4242120237,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 60622741917 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4398796818,0⟩,
  ⟨1372,1377,11,.off,4328980437,0⟩,
  ⟨1377,1410,11,.off,4331406293,0⟩,
  ⟨1410,1415,11,.off,4469267834,0⟩,
  ⟨1415,1420,11,.off,4391651351,0⟩,
  ⟨1420,1425,11,.off,4547000072,0⟩,
  ⟨1425,1429,11,.off,4481511478,0⟩,
  ⟨1429,1433,11,.off,4512921564,0⟩,
  ⟨1433,1439,11,.off,4706403922,0⟩,
  ⟨1439,1443,11,.off,4768574168,0⟩,
  ⟨1443,1474,11,.off,2881411115,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 343506 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 343506 47817925052 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148277073766 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67897691297) (y := 80379382469) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234652422912 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86375349146) (y := 148277073766) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117404141899 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60809234265) (y := 56594907634) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178727501500 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61323359601) (y := 117404141899) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413379924412 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234652422912) (y := 178727501500) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 109348442303 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 54772281777) (y := 54576160526) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 164483068807 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 55134626504) (y := 109348442303) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 115179727646 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56374676172) (y := 58805051474) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_343506 (atoms : Atoms) : Ideal.Paid params 98458 343506 108440666969 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 343506)
    (x := 60622741917) (y := 47817925052) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_343506 (atoms : Atoms) : Ideal.Paid params 20670 343506 223620394615 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 343506)
    (x := 115179727646) (y := 108440666969) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_343506 atoms)

private theorem M1996_343506 (atoms : Atoms) : Ideal.Paid params 1996 343506 388103463422 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 343506)
    (x := 164483068807) (y := 223620394615) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_343506 atoms)

private theorem M29_343506 (atoms : Atoms) : Ideal.Paid params 29 343506 801483387834 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 343506)
    (x := 413379924412) (y := 388103463422) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_343506 atoms)

private theorem budget : ticks 198459112363 ≤ params.sharpMainLo - ticks 801483387834 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 198459112363 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 801483387834) (amount := 198459112363)
    valid logRange (M29_343506 atoms) budget

end Ideal.G378
