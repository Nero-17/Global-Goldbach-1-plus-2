import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G634 and Blocks.VerifiedGroups.V634. -/
namespace Ideal.G634

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1315931779235840000,1368569050405273600,53,4256715⟩
def heads : Array DesignQuote := #[
  ⟨1,4,467509271236377501,155994601254026848,7705086447224976794470562⟩,
  ⟨1,5,905736230106844489,247093810647782685,7157420988966338738000840⟩,
  ⟨2,5,1165765480830533731,279439147915678016,7025225878352184724370218⟩,
  ⟨2,6,2124373077344002081,439041892013671036,6610935844195327056652821⟩,
  ⟨2,7,3426091453750813993,644168651142981930,6278087440684689272332861⟩,
  ⟨2,8,5128247039160949237,898622980139126297,6031509222996924724180937⟩,
  ⟨2,9,7288735539850371129,1205189499881683444,5854324241133635502989337⟩,
  ⟨2,10,9869930125963681803,1561232009551322316,5701091958695865421605158⟩,
  ⟨2,11,12948289810726137170,1970235843752875474,5582840897898734688091959⟩,
  ⟨2,12,16512043348917086242,2431238354716861426,5483496824107075278660292⟩,
  ⟨2,13,20544081101107665368,2943405778282510835,5394953604146621008398885⟩,
  ⟨2,14,25084471334985373778,3508152849338333054,5319388215183293134853535⟩,
  ⟨3,13,34372729547841703770,4290600437069754207,5214636241579831723434759⟩,
  ⟨3,14,42359101866796878960,5173100584123502342,5120874297476660303899669⟩,
  ⟨4,14,75104354357823507062,7962253516521683821,5056818605532098034817721⟩,
  ⟨5,14,131442624042365181523,12231738742704068918,5026351452813048767796743⟩,
  ⟨6,14,227450947533928229488,18713400759466262026,5012755511730092512455805⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9669946427,194112368⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8672926182,158064050⟩,
  ⟨35,66,16,.progression 13,8387225711,148483586⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 13,7627324167,124436790⟩,
  ⟨70,72,16,.progression 13,7191687552,111650467⟩,
  ⟨72,75,16,.progression 13,6994167720,106129249⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,16,.progression 12,6458484433,91829977⟩,
  ⟨79,80,16,.progression 11,6145872535,83817621⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,16,.progression 11,5727365752,73559196⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,16,.progression 10,5252839884,62669383⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73282593050 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,16,.progression 9,9991745598,114324254⟩,
  ⟨85,86,16,.progression 9,9435764278,102836508⟩,
  ⟨86,87,15,.progression 8,4508121274,47303529⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 8,7894615551,74099653⟩,
  ⟨90,91,15,.progression 7,3715782601,33136365⟩,
  ⟨91,92,15,.progression 7,3661421559,32243460⟩,
  ⟨92,93,15,.progression 7,6786807012,56144718⟩,
  ⟨93,94,15,.progression 7,3241989351,25852913⟩,
  ⟨94,95,15,.progression 6,3122980834,24143851⟩,
  ⟨95,96,15,.progression 6,5989639541,44731996⟩,
  ⟨96,97,15,.progression 6,5656039303,40315042⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10446264878,69688335⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75115992404 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 5,2413581562,15091631⟩,
  ⟨129,130,15,.progression 5,6754228829,39983940⟩,
  ⟨130,131,15,.progression 4,6433421111,36662857⟩,
  ⟨131,132,15,.progression 4,2031012664,11066945⟩,
  ⟨132,133,15,.progression 4,3922936181,20786320⟩,
  ⟨133,134,15,.progression 4,5620041758,28716852⟩,
  ⟨134,135,15,.progression 4,3618715591,17997573⟩,
  ⟨135,136,15,.progression 4,1741656157,8414149⟩,
  ⟨136,137,15,.progression 3,6548537825,30156459⟩,
  ⟨137,138,15,.progression 3,1544067350,6781952⟩,
  ⟨138,139,15,.progression 3,4454858939,18973899⟩,
  ⟨139,140,15,.progression 3,4267186700,17581774⟩,
  ⟨140,141,14,.progression 3,4059150635,16112626⟩,
  ⟨141,142,14,.progression 2,3882590085,14868107⟩,
  ⟨142,143,14,.progression 2,3691412238,13567187⟩,
  ⟨143,144,14,.progression 2,4696406660,16629424⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 65993195980 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5580516674,18986392⟩,
  ⟨145,146,14,.progression 1,3168705512,10321817⟩,
  ⟨146,147,14,.progression 1,3056926727,9687584⟩,
  ⟨147,148,14,.progression 1,2915786809,8919257⟩,
  ⟨148,149,14,.progression 1,2774162555,8186146⟩,
  ⟨149,150,14,.progression 1,4436455962,12718579⟩,
  ⟨150,151,14,.progression 0,5065786057,13971165⟩,
  ⟨151,152,14,.progression 0,4003713783,10589373⟩,
  ⟨152,153,14,.progression 0,3841406600,9841360⟩,
  ⟨153,154,14,.progression 0,2925667845,7224844⟩,
  ⟨154,155,14,.progression 0,4175311821,9946753⟩,
  ⟨155,156,14,.progression 0,2674328084,6195461⟩,
  ⟨156,157,14,.progression 0,4431723501,9899843⟩,
  ⟨157,158,14,.progression 20,3029461003,6557410⟩,
  ⟨158,159,14,.progression 20,3488288694,7305477⟩,
  ⟨159,160,14,.progression 20,3318699741,6686317⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59043979146 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,14,.progression 20,3690301418,7170902⟩,
  ⟨161,162,14,.progression 20,4520294781,8479260⟩,
  ⟨162,163,14,.progression 20,3824961923,6931872⟩,
  ⟨163,192,14,.progression 20,2745516796,4831062⟩,
  ⟨192,193,14,.progression 20,3486070440,5945188⟩,
  ⟨193,194,13,.progression 20,3330845211,5528847⟩,
  ⟨194,195,13,.progression 20,3604433421,5855144⟩,
  ⟨195,196,13,.progression 20,2274478125,3591782⟩,
  ⟨196,197,13,.progression 20,5045076751,7779420⟩,
  ⟨197,198,13,.progression 20,3090183643,4667733⟩,
  ⟨198,199,13,.progression 19,4264173980,6315505⟩,
  ⟨199,200,13,.progression 19,3114756875,4462509⟩,
  ⟨200,201,13,.progression 19,2982398686,4161535⟩,
  ⟨201,202,13,.progression 19,3125852647,4242398⟩,
  ⟨202,256,13,.progression 19,2985995859,3954325⟩,
  ⟨256,257,13,.progression 19,3886231295,5028444⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56060517777 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2729938163,3463423⟩,
  ⟨258,260,13,.progression 19,3537675159,4394660⟩,
  ⟨260,261,13,.progression 19,3824600956,4669872⟩,
  ⟨261,262,13,.progression 19,2792845188,3360436⟩,
  ⟨262,264,13,.progression 19,2866796351,3405316⟩,
  ⟨264,265,13,.progression 19,4503947725,5298206⟩,
  ⟨265,266,13,.progression 19,2797463707,3264364⟩,
  ⟨266,267,13,.progression 19,3205136593,3720938⟩,
  ⟨267,269,13,.progression 18,2547660488,2935832⟩,
  ⟨269,270,13,.progression 18,3417734190,3872388⟩,
  ⟨270,271,13,.progression 18,3410176086,3798524⟩,
  ⟨271,273,13,.progression 18,3267147548,3592560⟩,
  ⟨273,274,13,.progression 18,3397547123,3691337⟩,
  ⟨274,275,13,.progression 18,3110583295,3349161⟩,
  ⟨275,277,13,.progression 18,3106151938,3323025⟩,
  ⟨277,278,13,.progression 18,3088991890,3290613⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 51663827055 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,13,.progression 18,3072344891,3267456⟩,
  ⟨279,281,13,.progression 18,3382017250,3599928⟩,
  ⟨281,282,13,.progression 18,2808814512,2999160⟩,
  ⟨282,283,13,.progression 18,3302887525,3547229⟩,
  ⟨283,284,13,.progression 18,3064838911,3317315⟩,
  ⟨284,286,13,.progression 18,3128539533,3419371⟩,
  ⟨286,287,12,.progression 18,3439156310,3810881⟩,
  ⟨287,288,11,.progression 18,2937900570,3309248⟩,
  ⟨288,290,11,.progression 18,3306900035,3793325⟩,
  ⟨290,291,11,.progression 18,2610536034,3055528⟩,
  ⟨291,320,11,.progression 18,3479329334,4165087⟩,
  ⟨320,322,10,.progression 18,2889010534,3546898⟩,
  ⟨322,323,10,.progression 18,2904469124,3658808⟩,
  ⟨323,325,10,.progression 18,3436675922,4454595⟩,
  ⟨325,326,10,.progression 18,3339656881,4468821⟩,
  ⟨326,327,10,.progression 18,3134413377,4326997⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 50296231390 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,9,.progression 18,2941852082,4194605⟩,
  ⟨328,330,9,.progression 18,2979927046,4395924⟩,
  ⟨330,331,9,.progression 18,3005150826,4597073⟩,
  ⟨331,332,9,.progression 18,2921826121,4639968⟩,
  ⟨332,334,9,.progression 18,3326709562,5482769⟩,
  ⟨334,335,8,.progression 18,3088891021,5292920⟩,
  ⟨335,336,8,.progression 18,2996416473,5345463⟩,
  ⟨336,340,8,.progression 18,2905305309,5401842⟩,
  ⟨340,341,8,.progression 18,3304345710,6399015⟩,
  ⟨341,345,8,.progression 18,3160393864,6382706⟩,
  ⟨345,349,8,.progression 18,2836769596,5982026⟩,
  ⟨349,352,7,.progression 18,3067071634,6750411⟩,
  ⟨352,384,7,.progression 18,3103236576,7133137⟩,
  ⟨384,389,7,.progression 18,2832342350,6821289⟩,
  ⟨389,394,7,.progression 18,3114872491,7830586⟩,
  ⟨394,398,7,.progression 18,3151985328,8301108⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 48832046831 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,7,.progression 18,3156967570,8697686⟩,
  ⟨402,407,7,.progression 18,3100068688,8942793⟩,
  ⟨407,411,7,.progression 18,2868279109,8645430⟩,
  ⟨411,418,6,.progression 18,3062684889,9676708⟩,
  ⟨418,452,6,.progression 17,2908980782,9599591⟩,
  ⟨452,458,6,.progression 17,3210633715,11084262⟩,
  ⟨458,463,6,.progression 17,2898108026,10465874⟩,
  ⟨463,470,6,.progression 17,2960856558,11179338⟩,
  ⟨470,475,6,.progression 17,3327449923,13150976⟩,
  ⟨475,482,5,.geometry,2992538974,11319839⟩,
  ⟨482,516,5,.geometry,3041198498,10904970⟩,
  ⟨516,522,5,.geometry,2962674525,10082471⟩,
  ⟨522,528,5,.geometry,2984592629,9634877⟩,
  ⟨528,533,5,.geometry,3281827473,10034011⟩,
  ⟨533,540,5,.geometry,2882899848,8353151⟩,
  ⟨540,546,5,.geometry,2949933936,8103094⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 48749570214 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,5,.geometry,3088842369,8036664⟩,
  ⟨581,589,5,.geometry,3091749421,7618354⟩,
  ⟨589,596,5,.geometry,3025315059,7056417⟩,
  ⟨596,604,4,.geometry,3141068270,6939303⟩,
  ⟨604,611,4,.geometry,3089340462,6476583⟩,
  ⟨611,647,4,.geometry,2965597489,5888503⟩,
  ⟨647,654,4,.geometry,3021704234,5688339⟩,
  ⟨654,662,4,.geometry,2976680478,5312773⟩,
  ⟨662,674,4,.geometry,3164378803,5348162⟩,
  ⟨674,716,4,.geometry,3049146483,4878601⟩,
  ⟨716,728,4,.geometry,3128023409,4736485⟩,
  ⟨728,769,4,.geometry,3076577406,4410855⟩,
  ⟨769,782,4,.geometry,3039403448,4120949⟩,
  ⟨782,795,3,.geometry,3176649181,4074528⟩,
  ⟨795,837,3,.geometry,3078889879,3744765⟩,
  ⟨837,852,3,.geometry,3092435538,3564226⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 49293697436 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,3,.geometry,3099060713,3382824⟩,
  ⟨866,910,3,.geometry,3087632171,3192165⟩,
  ⟨910,924,3,.geometry,3078930781,3014294⟩,
  ⟨924,968,3,.geometry,3183169597,2950910⟩,
  ⟨968,981,3,.geometry,3126251748,2742029⟩,
  ⟨981,1024,3,.geometry,3176375467,2635295⟩,
  ⟨1024,1037,3,.geometry,3079654305,2418070⟩,
  ⟨1037,1051,2,.geometry,3237740961,2406348⟩,
  ⟨1051,1097,2,.geometry,3103192396,2186757⟩,
  ⟨1097,1155,2,.geometry,3083854334,2060149⟩,
  ⟨1155,1182,2,.geometry,3190458760,2018488⟩,
  ⟨1182,1238,2,.geometry,3163257382,1896041⟩,
  ⟨1238,1291,2,.geometry,3188285895,1810772⟩,
  ⟨1291,1345,2,.geometry,3137409580,1686967⟩,
  ⟨1345,1372,1,.geometry,3236379195,1648276⟩,
  ⟨1372,1377,1,.geometry,3167070941,1526910⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 50376300521 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3150803957,1439589⟩,
  ⟨1410,1415,1,.geometry,3231408658,1396775⟩,
  ⟨1415,1420,1,.geometry,3155799180,1291593⟩,
  ⟨1420,1425,1,.geometry,3246481578,1257006⟩,
  ⟨1425,1429,1,.geometry,3178657652,1164369⟩,
  ⟨1429,1433,1,.geometry,3179058385,1101013⟩,
  ⟨1433,1439,1,.geometry,3292008054,1077669⟩,
  ⟨1439,1443,1,.geometry,3311354644,1024418⟩,
  ⟨1443,1476,1,.geometry,3278833412,957784⟩,
  ⟨1476,1480,0,.geometry,3269085518,904634⟩,
  ⟨1480,1485,0,.geometry,3232990920,847183⟩,
  ⟨1485,1490,0,.geometry,3258756531,809180⟩,
  ⟨1490,1495,0,.geometry,3323164439,780842⟩,
  ⟨1495,1499,0,.geometry,3326184829,739741⟩,
  ⟨1499,1539,0,.geometry,3265531782,687027⟩,
  ⟨1539,1544,0,.geometry,3338321714,664616⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 52054584692 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,0,.geometry,3347808527,630158⟩,
  ⟨1549,1554,0,.geometry,3354307041,596891⟩,
  ⟨1554,1600,0,.geometry,3336858452,560913⟩,
  ⟨1600,1605,0,.geometry,3399572532,539914⟩,
  ⟨1605,1610,0,.geometry,3379261786,506886⟩,
  ⟨1610,1615,0,.geometry,3391528000,480025⟩,
  ⟨1615,1666,0,.geometry,3436210538,458930⟩,
  ⟨1666,1671,20,.geometry,3462034595,436717⟩,
  ⟨1671,1676,20,.geometry,3433738961,410133⟩,
  ⟨1676,1729,20,.geometry,3484383757,394060⟩,
  ⟨1729,1734,20,.geometry,3470023561,371428⟩,
  ⟨1734,1739,20,.geometry,3489968238,353429⟩,
  ⟨1739,1795,20,.geometry,3488611012,334205⟩,
  ⟨1795,1800,20,.geometry,3493680566,316471⟩,
  ⟨1800,1856,20,.geometry,3512242006,300694⟩,
  ⟨1856,1861,20,.geometry,3501978089,283401⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1075185 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1075185 54989181916 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1861,1864,20,.geometry,2352745335,181523⟩,
  ⟨1864,1920,20,.off,1217649335,0⟩,
  ⟨1920,1925,20,.off,3601719278,0⟩,
  ⟨1925,1985,20,.off,3551259861,0⟩,
  ⟨1985,1991,20,.off,3617564451,0⟩,
  ⟨1991,2051,20,.off,3613321133,0⟩,
  ⟨2051,2058,20,.off,3666895477,0⟩,
  ⟨2058,2122,20,.off,3707418309,0⟩,
  ⟨2122,2180,20,.off,3666341979,0⟩,
  ⟨2180,2184,20,.off,3745061408,0⟩,
  ⟨2184,2244,20,.off,3764901353,0⟩,
  ⟨2244,2306,20,.off,3792668497,0⟩,
  ⟨2306,2369,20,.off,3870635222,0⟩,
  ⟨2369,2433,20,.off,3874653958,0⟩,
  ⟨2433,2497,20,.off,3913838633,0⟩,
  ⟨2497,2561,20,.off,3955411632,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1075185 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1075185 2235223 55912267384 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,20,.off,3990873686,0⟩,
  ⟨2625,2689,20,.off,4060861138,0⟩,
  ⟨2689,2754,19,.off,4114932022,0⟩,
  ⟨2754,2819,19,.off,4139673117,0⟩,
  ⟨2819,2884,19,.off,4170457865,0⟩,
  ⟨2884,3009,19,.off,4167091572,0⟩,
  ⟨3009,3076,19,.off,4217798664,0⟩,
  ⟨3076,3203,19,.off,4276819640,0⟩,
  ⟨3203,3328,19,.off,4291899971,0⟩,
  ⟨3328,3396,19,.off,4309409472,0⟩,
  ⟨3396,3530,19,.off,4376590565,0⟩,
  ⟨3530,3531,19,.off,4393954274,0⟩,
  ⟨3531,3532,19,.off,4473976728,0⟩,
  ⟨3532,3533,19,.off,905974849,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4256715 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 4256715 55890313563 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141109188384 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75115992404) (y := 65993195980) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 214391781434 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73282593050) (y := 141109188384) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 115104496923 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59043979146) (y := 56060517777) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 101960058445 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 51663827055) (y := 50296231390) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 217064555368 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 115104496923) (y := 101960058445) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 431456336802 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 214391781434) (y := 217064555368) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 97581617045 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 48832046831) (y := 48749570214) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 99669997957 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 49293697436) (y := 50376300521) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 197251615002 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 97581617045) (y := 99669997957) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1075185 (atoms : Atoms) : Ideal.Paid params 225653 1075185 107043766608 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1075185)
    (x := 52054584692) (y := 54989181916) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1075185_4256715 (atoms : Atoms) : Ideal.Paid params 1075185 4256715 111802580947 [] :=
  Ideal.Paid.append (o := params) (a := 1075185) (b := 2235223) (c := 4256715)
    (x := 55912267384) (y := 55890313563) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_4256715 (atoms : Atoms) : Ideal.Paid params 225653 4256715 218846347555 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1075185) (c := 4256715)
    (x := 107043766608) (y := 111802580947) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1075185 atoms) (M1075185_4256715 atoms)

private theorem M9948_4256715 (atoms : Atoms) : Ideal.Paid params 9948 4256715 416097962557 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 4256715)
    (x := 197251615002) (y := 218846347555) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_4256715 atoms)

private theorem M53_4256715 (atoms : Atoms) : Ideal.Paid params 53 4256715 847554299359 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 4256715)
    (x := 431456336802) (y := 416097962557) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_4256715 atoms)

private theorem budget : ticks 152003772631 ≤ params.sharpMainLo - ticks 847554299359 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 152003772631 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 847554299359) (amount := 152003772631)
    valid logRange (M53_4256715 atoms) budget

end Ideal.G634
