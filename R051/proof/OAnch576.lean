import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G576 and Blocks.VerifiedGroups.V576. -/
namespace Ideal.G576

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨140000000000000000,146720000000000000,47,1931873⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1402160210811732750,467861081953332279,7537584597630343289013868⟩,
  ⟨1,5,2716496491882589599,741087041886708740,7001824908092892417981020⟩,
  ⟨2,5,3496379723329832540,838097607436087349,6872503603721783587042057⟩,
  ⟨2,6,6371448684564263777,1316780279375544931,6467219873058755018652984⟩,
  ⟨2,7,10275580204896317683,1931999182416540919,6141607303124355997895951⟩,
  ⟨2,8,15380708507669453420,2695161988788162916,5900389480523050727199735⟩,
  ⟨2,9,21860475200663560746,3614620370452623679,5727056345408759565694230⟩,
  ⟨2,10,29602029420507020748,4682467798865579435,5577155198955216857252874⟩,
  ⟨2,11,38834688095010241515,5909157535909670225,5461474812937105707190241⟩,
  ⟨2,12,49523146778142295003,7291802395596733869,5364290392540686502362745⟩,
  ⟨2,13,61616090040608782262,8827901741371302496,5277672024846851780818449⟩,
  ⟨3,13,103091160370934896364,12868425872302913247,5101274604249674175753472⟩,
  ⟨4,13,180202024779300148395,19496813078932201084,5045704630753160478188527⟩,
  ⟨5,13,309553951677289543844,29375618712170182275,5020090156744646626726486⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨26,27,13,.progression 11,10955259043,256062124⟩,
  ⟨27,28,14,.geometry,0,0⟩,
  ⟨28,29,14,.geometry,0,0⟩,
  ⟨29,31,13,.progression 10,9696414144,204601929⟩,
  ⟨31,32,14,.geometry,0,0⟩,
  ⟨32,33,14,.geometry,0,0⟩,
  ⟨33,35,13,.progression 10,8698055177,167526728⟩,
  ⟨35,66,13,.progression 9,8411975065,157583823⟩,
  ⟨66,67,14,.geometry,0,0⟩,
  ⟨67,70,13,.progression 8,7651066340,132406345⟩,
  ⟨70,72,13,.progression 8,7214856057,118774202⟩,
  ⟨72,75,13,.progression 8,7017078909,112888009⟩,
  ⟨75,76,14,.geometry,0,0⟩,
  ⟨76,79,13,.progression 7,6480699498,97579191⟩,
  ⟨79,80,13,.progression 7,6167684996,89091709⟩,
  ⟨80,81,14,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 89 47 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 47 89 73629603289 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨81,82,13,.progression 7,5748644232,78350591⟩,
  ⟨82,83,14,.geometry,0,0⟩,
  ⟨83,84,13,.progression 6,5273518882,66978445⟩,
  ⟨84,85,13,.progression 6,10032462201,122305101⟩,
  ⟨85,86,13,.progression 5,9475792068,110324933⟩,
  ⟨86,87,13,.progression 5,4528373665,50740622⟩,
  ⟨87,88,14,.geometry,0,0⟩,
  ⟨88,89,14,.geometry,0,0⟩,
  ⟨89,90,13,.progression 5,7936986993,79840389⟩,
  ⟨90,91,13,.progression 5,3737362195,35869540⟩,
  ⟨91,92,13,.progression 4,3683096139,34945165⟩,
  ⟨92,93,12,.progression 4,6829774446,60911212⟩,
  ⟨93,94,12,.progression 4,3262923853,28066978⟩,
  ⟨94,95,12,.progression 4,3143484964,26269670⟩,
  ⟨95,96,12,.progression 4,6029723306,48820538⟩,
  ⟨96,97,12,.progression 3,5694922742,44169391⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 182 89 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 89 182 76164658261 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨97,98,14,.geometry,0,0⟩,
  ⟨98,99,12,.progression 3,10520935171,76558003⟩,
  ⟨99,128,14,.geometry,0,0⟩,
  ⟨128,129,12,.progression 3,2431545321,16646350⟩,
  ⟨129,130,12,.progression 2,6806400468,44251761⟩,
  ⟨130,131,12,.progression 2,6484465257,40493373⟩,
  ⟨131,132,12,.progression 2,2047630617,12235987⟩,
  ⟨132,133,12,.progression 2,3955688471,22998703⟩,
  ⟨133,134,12,.progression 1,5668254426,31772053⟩,
  ⟨134,135,12,.progression 1,3650416175,19902469⟩,
  ⟨135,136,12,.progression 1,1757274012,9299375⟩,
  ⟨136,137,12,.progression 1,6609582448,33392607⟩,
  ⟨137,138,12,.progression 1,1559013354,7549505⟩,
  ⟨138,139,12,.progression 1,4499101012,21202027⟩,
  ⟨139,140,12,.progression 0,4310801934,19624816⟩,
  ⟨140,141,12,.progression 0,4102326013,17948739⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 388 182 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 182 388 64777310447 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨141,142,12,.progression 0,3926310894,16600118⟩,
  ⟨142,143,12,.progression 0,3735731645,15209483⟩,
  ⟨143,144,12,.progression 0,4756215932,18719057⟩,
  ⟨144,145,12,.progression 0,5656214052,21490481⟩,
  ⟨145,146,11,.progression 0,3213716577,11774400⟩,
  ⟨146,147,11,.progression 17,3101008593,11069688⟩,
  ⟨147,148,11,.progression 17,2958697925,10176950⟩,
  ⟨148,149,11,.progression 17,2815902466,9325099⟩,
  ⟨149,150,11,.progression 17,4504479460,14466974⟩,
  ⟨150,151,11,.progression 17,5145293796,15947748⟩,
  ⟨151,152,11,.progression 17,4068186734,12159184⟩,
  ⟨152,153,11,.progression 17,3904555246,11356665⟩,
  ⟨153,154,11,.progression 17,2974987916,8390237⟩,
  ⟨154,155,11,.progression 17,4247565903,11631118⟩,
  ⟨155,156,11,.progression 17,2721616858,7287501⟩,
  ⟨156,157,11,.progression 17,4512485000,11744949⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 835 388 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 388 835 62450318649 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨157,158,11,.progression 17,3086060979,7865013⟩,
  ⟨158,159,11,.progression 17,3555039150,8896312⟩,
  ⟨159,160,11,.progression 16,3384108227,8297547⟩,
  ⟨160,161,11,.progression 16,3765183250,8945125⟩,
  ⟨161,162,11,.progression 16,4614816484,10636799⟩,
  ⟨162,163,11,.progression 16,3907480778,8749106⟩,
  ⟨163,192,11,.progression 16,2806454670,6133148⟩,
  ⟨192,193,11,.progression 16,3565981816,7599663⟩,
  ⟨193,194,11,.progression 16,3410817554,7115230⟩,
  ⟨194,195,11,.progression 16,3695225143,7580497⟩,
  ⟨195,196,11,.progression 16,2335758742,4691712⟩,
  ⟨196,197,11,.progression 16,5189629632,10249707⟩,
  ⟨197,198,11,.progression 16,3184041566,6202952⟩,
  ⟨198,199,11,.progression 16,4400981937,8482339⟩,
  ⟨199,200,11,.progression 16,3221038013,6149793⟩,
  ⟨200,201,11,.progression 16,3089532400,5865361⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1811 835 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 835 1811 57335610645 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨201,202,11,.progression 15,3244716047,6118829⟩,
  ⟨202,256,11,.progression 15,3105796765,5747082⟩,
  ⟨256,257,11,.progression 15,4050866023,7367949⟩,
  ⟨257,258,11,.progression 15,2851508425,5114624⟩,
  ⟨258,260,11,.progression 15,3704774115,6552515⟩,
  ⟨260,261,11,.progression 15,4015331814,7027281⟩,
  ⟨261,262,10,.progression 15,2937223516,5103857⟩,
  ⟨262,264,10,.progression 15,3018212613,5223226⟩,
  ⟨264,265,10,.progression 15,4746778585,8202879⟩,
  ⟨265,266,10,.progression 15,2951817115,5106492⟩,
  ⟨266,267,10,.progression 15,3386018868,5878485⟩,
  ⟨267,269,10,.progression 15,2694882459,4707511⟩,
  ⟨269,270,10,.progression 15,3619614757,6372026⟩,
  ⟨270,271,10,.progression 15,3616853238,6439741⟩,
  ⟨271,273,9,.progression 15,3467577697,6253188⟩,
  ⟨273,274,9,.progression 15,3608508159,6617053⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3942 1811 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1811 3942 55118312934 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨274,275,9,.progression 15,3306053736,6173822⟩,
  ⟨275,277,9,.progression 15,3303694364,6291121⟩,
  ⟨277,278,8,.progression 15,3286825058,6404705⟩,
  ⟨278,279,8,.progression 15,3268815193,6528178⟩,
  ⟨279,281,8,.progression 15,3597932706,7388849⟩,
  ⟨281,282,8,.progression 15,2987856414,6303524⟩,
  ⟨282,283,8,.progression 15,3513059000,7641090⟩,
  ⟨283,284,8,.progression 15,3259532102,7307716⟩,
  ⟨284,286,7,.progression 15,3325456316,7692456⟩,
  ⟨286,287,7,.progression 15,3654144338,8762856⟩,
  ⟨287,288,7,.progression 15,3121512516,7767658⟩,
  ⟨288,290,7,.progression 15,3515863094,9069028⟩,
  ⟨290,291,7,.progression 15,2777387063,7432994⟩,
  ⟨291,320,7,.progression 15,3704400463,10302377⟩,
  ⟨320,322,7,.progression 15,3078968859,8915103⟩,
  ⟨322,323,7,.progression 15,3099891297,9326109⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 8595 3942 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3942 8595 52924700105 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨323,325,6,.progression 15,3671640258,11510817⟩,
  ⟨325,326,6,.progression 15,3569233505,11703130⟩,
  ⟨326,327,6,.progression 15,3351026151,11463505⟩,
  ⟨327,328,6,.progression 15,3146675251,11231394⟩,
  ⟨328,330,6,.progression 15,3191081310,11886095⟩,
  ⟨330,331,6,.progression 15,3222106272,12546293⟩,
  ⟨331,332,5,.progression 15,3134421167,12772252⟩,
  ⟨332,334,5,.progression 15,3568303090,15207490⟩,
  ⟨334,335,5,.progression 15,3314844594,14784783⟩,
  ⟨335,336,5,.progression 15,3218064008,15029064⟩,
  ⟨336,340,5,.progression 15,3122732389,15279051⟩,
  ⟨340,341,5,.progression 14,3554540605,18180338⟩,
  ⟨341,345,5,.progression 14,3402645913,18179146⟩,
  ⟨345,349,5,.progression 14,3057037819,17077530⟩,
  ⟨349,352,5,.progression 14,3310928829,19310702⟩,
  ⟨352,384,5,.progression 14,3356686354,20444128⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 18749 8595 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 8595 18749 53428573233 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨384,389,4,.geometry,3069764260,18792164⟩,
  ⟨389,394,4,.geometry,3376986501,19645806⟩,
  ⟨394,398,4,.geometry,3418375047,18818606⟩,
  ⟨398,402,4,.geometry,3424945915,17871619⟩,
  ⟨402,407,4,.geometry,3364436964,16621199⟩,
  ⟨407,411,4,.geometry,3114004670,14598901⟩,
  ⟨411,418,4,.geometry,3329660606,14770780⟩,
  ⟨418,452,4,.geometry,3167862895,13324614⟩,
  ⟨452,458,4,.geometry,3502726496,13935019⟩,
  ⟨458,463,4,.geometry,3167723820,11921117⟩,
  ⟨463,470,4,.geometry,3242570210,11548732⟩,
  ⟨470,475,3,.geometry,3645026678,12288258⟩,
  ⟨475,482,3,.geometry,3280823096,10481623⟩,
  ⟨482,516,3,.geometry,3337854362,10097474⟩,
  ⟨516,522,3,.geometry,3255322596,9335880⟩,
  ⟨522,528,3,.geometry,3283269824,8921430⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 40917 18749 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 18749 40917 53204327162 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨528,533,3,.geometry,3614800243,9291009⟩,
  ⟨533,540,3,.geometry,3179506650,7734614⟩,
  ⟨540,546,3,.geometry,3257774465,7503073⟩,
  ⟨546,581,3,.geometry,3415967981,7441562⟩,
  ⟨581,589,2,.geometry,3421666841,7054228⟩,
  ⟨589,596,2,.geometry,3343573071,6533901⟩,
  ⟨596,604,2,.geometry,3469303270,6425459⟩,
  ⟨604,611,2,.geometry,3413685965,5997003⟩,
  ⟨611,647,2,.geometry,3278521855,5452469⟩,
  ⟨647,654,2,.geometry,3342183953,5267126⟩,
  ⟨654,662,2,.geometry,3294058270,4919371⟩,
  ⟨662,674,1,.geometry,3501758349,4952140⟩,
  ⟨674,716,1,.geometry,3373107817,4517349⟩,
  ⟨716,728,1,.geometry,3459160971,4385756⟩,
  ⟨728,769,1,.geometry,3401059224,4084239⟩,
  ⟨769,782,1,.geometry,3358708073,3815800⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 89305 40917 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 40917 89305 54220212097 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨782,795,1,.geometry,3509300116,3772816⟩,
  ⟨795,837,1,.geometry,3408112168,3467471⟩,
  ⟨837,852,1,.geometry,3430299383,3300301⟩,
  ⟨852,866,1,.geometry,3445214563,3132332⟩,
  ⟨866,910,1,.geometry,3440324314,2955791⟩,
  ⟨910,924,1,.geometry,3438739045,2791090⟩,
  ⟨924,968,0,.geometry,3556376439,2732401⟩,
  ⟨968,981,0,.geometry,3489570531,2538987⟩,
  ⟨981,1024,0,.geometry,3542133532,2440157⟩,
  ⟨1024,1037,0,.geometry,3430920870,2239016⟩,
  ⟨1037,1051,0,.geometry,3608875885,2228162⟩,
  ⟨1051,1097,0,.geometry,3465243190,2024832⟩,
  ⟨1097,1155,0,.geometry,3450214168,1907599⟩,
  ⟨1155,1182,0,.geometry,3576675652,1869023⟩,
  ⟨1182,1238,0,.geometry,3553532473,1755643⟩,
  ⟨1238,1291,0,.geometry,3589317385,1676688⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 194929 89305 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 89305 194929 55975682023 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1291,1345,0,.geometry,3539986534,1562051⟩,
  ⟨1345,1372,0,.geometry,3662658446,1526224⟩,
  ⟨1372,1377,0,.geometry,3596244602,1413845⟩,
  ⟨1377,1410,0,.geometry,3589923861,1332991⟩,
  ⟨1410,1415,17,.geometry,3694570507,1293347⟩,
  ⟨1415,1420,17,.geometry,3605601943,1195953⟩,
  ⟨1420,1425,17,.geometry,3706491064,1163928⟩,
  ⟨1425,1429,17,.geometry,3626314775,1078151⟩,
  ⟨1429,1433,17,.geometry,3623914869,1019486⟩,
  ⟨1433,1439,17,.geometry,3749610438,997871⟩,
  ⟨1439,1443,17,.geometry,3768470928,948563⟩,
  ⟨1443,1476,17,.geometry,3728181043,886863⟩,
  ⟨1476,1480,17,.geometry,3725562998,837649⟩,
  ⟨1480,1485,17,.geometry,3693903254,784452⟩,
  ⟨1485,1490,17,.geometry,3733120764,749263⟩,
  ⟨1490,1495,17,.geometry,3817503011,723024⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 425493 194929 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 194929 425493 58879572698 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1495,1499,17,.geometry,3831911333,684966⟩,
  ⟨1499,1539,17,.geometry,3773257959,636155⟩,
  ⟨1539,1544,17,.geometry,3869157628,615404⟩,
  ⟨1544,1549,17,.geometry,3892560947,583498⟩,
  ⟨1549,1552,17,.geometry,1610582625,231339⟩,
  ⟨1552,1554,17,.off,2301505620,0⟩,
  ⟨1554,1600,17,.off,3905990050,0⟩,
  ⟨1600,1605,17,.off,3993396429,0⟩,
  ⟨1605,1610,17,.off,3983948490,0⟩,
  ⟨1610,1615,17,.off,4013531243,0⟩,
  ⟨1615,1666,17,.off,4082142491,0⟩,
  ⟨1666,1671,17,.off,4135007109,0⟩,
  ⟨1671,1676,17,.off,4136412223,0⟩,
  ⟨1676,1729,17,.off,4234436499,0⟩,
  ⟨1729,1734,17,.off,4255418491,0⟩,
  ⟨1734,1739,17,.off,4320138657,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 884559 425493 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 425493 884559 60342149156 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1739,1795,16,.off,4336665819,0⟩,
  ⟨1795,1800,16,.off,4354206298,0⟩,
  ⟨1800,1856,16,.off,4389102169,0⟩,
  ⟨1856,1861,16,.off,4388347052,0⟩,
  ⟨1861,1920,16,.off,4487908325,0⟩,
  ⟨1920,1925,16,.off,4539718081,0⟩,
  ⟨1925,1985,16,.off,4489749336,0⟩,
  ⟨1985,1991,16,.off,4587990808,0⟩,
  ⟨1991,2051,16,.off,4597537732,0⟩,
  ⟨2051,2058,16,.off,4681327895,0⟩,
  ⟨2058,2122,16,.off,4749397355,0⟩,
  ⟨2122,2180,16,.off,4713381269,0⟩,
  ⟨2180,2184,16,.off,4832095752,0⟩,
  ⟨2184,2244,16,.off,4875816128,0⟩,
  ⟨2244,2306,16,.off,4930555327,0⟩,
  ⟨2306,2369,16,.off,5051571966,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1930871 884559 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 884559 1930871 74005371312 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2369,3525,16,.off,55794166,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 1931873 1930871 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 1930871 1931873 55794166 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M89_388 (atoms : Atoms) : Ideal.Paid params 89 388 140941968708 [] :=
  Ideal.Paid.append (o := params) (a := 89) (b := 182) (c := 388)
    (x := 76164658261) (y := 64777310447) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M47_388 (atoms : Atoms) : Ideal.Paid params 47 388 214571571997 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 89) (c := 388)
    (x := 73629603289) (y := 140941968708) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M89_388 atoms)

private theorem M388_1811 (atoms : Atoms) : Ideal.Paid params 388 1811 119785929294 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 835) (c := 1811)
    (x := 62450318649) (y := 57335610645) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1811_8595 (atoms : Atoms) : Ideal.Paid params 1811 8595 108043013039 [] :=
  Ideal.Paid.append (o := params) (a := 1811) (b := 3942) (c := 8595)
    (x := 55118312934) (y := 52924700105) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M388_8595 (atoms : Atoms) : Ideal.Paid params 388 8595 227828942333 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 1811) (c := 8595)
    (x := 119785929294) (y := 108043013039) (xs := []) (ys := [])
    (by decide) (by decide) (M388_1811 atoms) (M1811_8595 atoms)

private theorem M47_8595 (atoms : Atoms) : Ideal.Paid params 47 8595 442400514330 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 388) (c := 8595)
    (x := 214571571997) (y := 227828942333) (xs := []) (ys := [])
    (by decide) (by decide) (M47_388 atoms) (M388_8595 atoms)

private theorem M8595_40917 (atoms : Atoms) : Ideal.Paid params 8595 40917 106632900395 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 18749) (c := 40917)
    (x := 53428573233) (y := 53204327162) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M40917_194929 (atoms : Atoms) : Ideal.Paid params 40917 194929 110195894120 [] :=
  Ideal.Paid.append (o := params) (a := 40917) (b := 89305) (c := 194929)
    (x := 54220212097) (y := 55975682023) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M8595_194929 (atoms : Atoms) : Ideal.Paid params 8595 194929 216828794515 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 40917) (c := 194929)
    (x := 106632900395) (y := 110195894120) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_40917 atoms) (M40917_194929 atoms)

private theorem M194929_884559 (atoms : Atoms) : Ideal.Paid params 194929 884559 119221721854 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 425493) (c := 884559)
    (x := 58879572698) (y := 60342149156) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M884559_1931873 (atoms : Atoms) : Ideal.Paid params 884559 1931873 74061165478 [] :=
  Ideal.Paid.append (o := params) (a := 884559) (b := 1930871) (c := 1931873)
    (x := 74005371312) (y := 55794166) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M194929_1931873 (atoms : Atoms) : Ideal.Paid params 194929 1931873 193282887332 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 884559) (c := 1931873)
    (x := 119221721854) (y := 74061165478) (xs := []) (ys := [])
    (by decide) (by decide) (M194929_884559 atoms) (M884559_1931873 atoms)

private theorem M8595_1931873 (atoms : Atoms) : Ideal.Paid params 8595 1931873 410111681847 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 194929) (c := 1931873)
    (x := 216828794515) (y := 193282887332) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_194929 atoms) (M194929_1931873 atoms)

private theorem M47_1931873 (atoms : Atoms) : Ideal.Paid params 47 1931873 852512196177 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 8595) (c := 1931873)
    (x := 442400514330) (y := 410111681847) (xs := []) (ys := [])
    (by decide) (by decide) (M47_8595 atoms) (M8595_1931873 atoms)

private theorem budget : ticks 146875471262 ≤ params.sharpMainLo - ticks 852512196177 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 146875471262 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 852512196177) (amount := 146875471262)
    valid logRange (M47_1931873 atoms) budget

end Ideal.G576
