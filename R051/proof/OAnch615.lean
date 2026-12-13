import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G615 and Blocks.VerifiedGroups.V615. -/
namespace Ideal.G615

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨657965889617920000,684284525202636800,53,3079677⟩
def heads : Array DesignQuote := #[
  ⟨1,4,661157970914198362,220609680974467475,7705086453310814201695124⟩,
  ⟨1,5,1280904495674047132,349443418551420265,7157420994619604368731500⟩,
  ⟨2,5,1648641393462250030,395186633241664178,7025225883901036478016142⟩,
  ⟨2,6,3004317289192273550,620898998766230063,6610935849416953177649263⟩,
  ⟨2,7,4845225117932175078,910992043827143987,6278087445643416167098095⟩,
  ⟨2,8,7252436696687376063,1270844807263484543,6031509227760892617695586⟩,
  ⟨2,9,10307828922029745655,1704395337693219366,5854324245757654416306576⟩,
  ⟨2,10,13958189423232759296,2207915484160725296,5701091963198854316266340⟩,
  ⟨2,11,18311647577639418536,2786334254138570453,5582840902308323367950573⟩,
  ⟨2,12,23351556333417475645,3438290258093983349,5483496828438197365754705⟩,
  ⟨2,13,29053719009199376356,4162604375441785910,5394953608407807521910537⟩,
  ⟨2,14,35474800696047636682,4961277343450502297,5319388219384794572280139⟩,
  ⟨3,13,48610381605349103862,6067825334990142654,5214636245698595156063747⟩,
  ⟨3,14,59904818022720454771,7315869013017252110,5120874301521366170697881⟩,
  ⟨4,14,106213599114978914921,11260326921553234414,5056818609526209722192772⟩,
  ⟨5,14,185887945594757679430,17298290838903765938,5026351456783096073937501⟩,
  ⟨6,14,321664220934775775375,26464745179036379706,5012755515689401108862958⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9682386089,197552063⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8685453774,161551064⟩,
  ⟨35,66,16,.progression 13,8399781287,151985448⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 12,7639956057,127930503⟩,
  ⟨70,72,16,.progression 11,7204365910,114776980⟩,
  ⟨72,75,16,.progression 11,7006869179,109039358⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,15,.progression 10,6471151199,94114635⟩,
  ⟨79,80,15,.progression 10,6157683858,85900726⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 9,5738031169,75418890⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 8,5262205186,64320842⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73430474217 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 8,10009067032,117268226⟩,
  ⟨85,86,15,.progression 8,9451560552,105579557⟩,
  ⟨86,87,15,.progression 7,4515939955,48563488⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7910391528,76195752⟩,
  ⟨90,91,15,.progression 6,3723701729,34143477⟩,
  ⟨91,92,15,.progression 6,3669348739,33226880⟩,
  ⟨92,93,15,.progression 6,6802739652,57890443⟩,
  ⟨93,94,15,.progression 5,3249979383,26648378⟩,
  ⟨94,95,15,.progression 5,3130990417,24878527⟩,
  ⟨95,96,15,.progression 5,6005702529,46094229⟩,
  ⟨96,97,15,.progression 5,5672161358,41544268⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10478675414,72104226⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75304395739 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 4,2421725255,15633311⟩,
  ⟨129,130,15,.progression 4,6778767736,41391647⟩,
  ⟨130,131,15,.progression 4,6458035635,37962630⟩,
  ⟨131,132,15,.progression 4,2039245654,11503145⟩,
  ⟨132,133,15,.progression 3,3939438609,21640195⟩,
  ⟨133,134,14,.progression 3,5644547444,29865491⟩,
  ⟨134,135,14,.progression 3,3634269503,18701711⟩,
  ⟨135,136,14,.progression 3,1749018650,8734777⟩,
  ⟨136,137,14,.progression 3,6575427066,31342653⟩,
  ⟨137,138,14,.progression 2,1550219280,7063378⟩,
  ⟨138,139,14,.progression 2,4472227177,19730496⟩,
  ⟨139,140,14,.progression 2,4283403494,18249251⟩,
  ⟨140,141,14,.progression 2,4074341184,16685856⟩,
  ⟨141,142,14,.progression 1,3897825566,15407888⟩,
  ⟨142,143,14,.progression 1,3706698659,14084478⟩,
  ⟨143,144,14,.progression 1,4716851698,17294133⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66267333650 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5606158174,19800701⟩,
  ⟨145,146,14,.progression 1,3184145961,10813835⟩,
  ⟨146,147,14,.progression 0,3072403649,10165398⟩,
  ⟨147,148,14,.progression 0,2931311504,9336973⟩,
  ⟨148,149,14,.progression 0,2789737617,8546386⟩,
  ⟨149,150,14,.progression 0,4462484132,13246291⟩,
  ⟨150,151,14,.progression 0,5097120351,14584159⟩,
  ⟨151,152,14,.progression 0,4029915047,11103689⟩,
  ⟨152,153,14,.progression 0,3867677823,10358405⟩,
  ⟨153,154,14,.progression 0,2946751312,7641075⟩,
  ⟨154,155,14,.progression 20,4207038082,10493283⟩,
  ⟨155,156,14,.progression 20,2695533148,6513595⟩,
  ⟨156,157,14,.progression 20,4468961573,10356321⟩,
  ⟨157,158,14,.progression 20,3056134162,6854634⟩,
  ⟨158,159,13,.progression 20,3519742968,7664085⟩,
  ⟨159,160,13,.progression 20,3347982787,7047268⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59447624388 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,13,.progression 20,3722139779,7594650⟩,
  ⟨161,162,13,.progression 20,4558353942,9027504⟩,
  ⟨162,163,13,.progression 20,3856316100,7422300⟩,
  ⟨163,192,13,.progression 20,2767451397,5200957⟩,
  ⟨192,193,13,.progression 20,3513074363,6441468⟩,
  ⟨193,194,13,.progression 20,3357103704,6027984⟩,
  ⟨194,195,13,.progression 20,3634050993,6419399⟩,
  ⟨195,196,13,.progression 19,2294295681,3943128⟩,
  ⟨196,197,13,.progression 19,5091473758,8474239⟩,
  ⟨197,198,13,.progression 19,3120106157,5044846⟩,
  ⟨198,199,13,.progression 19,4307526514,6787758⟩,
  ⟨199,200,13,.progression 19,3148219206,4828217⟩,
  ⟨200,201,13,.progression 19,3015957109,4529293⟩,
  ⟨201,202,13,.progression 19,3162884641,4649442⟩,
  ⟨202,256,13,.progression 19,3023139563,4363753⟩,
  ⟨256,257,13,.progression 19,3937037211,5590070⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56605475126 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2767301089,3877528⟩,
  ⟨258,260,13,.progression 19,3588794961,4962984⟩,
  ⟨260,261,13,.progression 19,3882715835,5317795⟩,
  ⟨261,262,13,.progression 19,2837420150,3858770⟩,
  ⟨262,264,13,.progression 19,2914950704,3945196⟩,
  ⟨264,265,13,.progression 18,4583289307,6126956⟩,
  ⟨265,266,13,.progression 18,2849373013,3737874⟩,
  ⟨266,267,13,.progression 18,3267615786,4219934⟩,
  ⟨267,269,13,.progression 18,2599886863,3312036⟩,
  ⟨269,270,13,.progression 18,3491054456,4401967⟩,
  ⟨270,271,13,.progression 18,3487231659,4356792⟩,
  ⟨271,273,13,.progression 18,3344418200,4153888⟩,
  ⟨273,274,13,.progression 18,3482105308,4307438⟩,
  ⟨274,275,13,.progression 18,3191859494,3943025⟩,
  ⟨275,277,13,.progression 18,3191205075,3946171⟩,
  ⟨277,278,12,.progression 18,3176040904,3943538⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 52723674696 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,11,.progression 18,3160219381,3950331⟩,
  ⟨279,281,11,.progression 18,3477028939,4392544⟩,
  ⟨281,282,11,.progression 18,2886368323,3689784⟩,
  ⟨282,283,11,.progression 18,3392298013,4402110⟩,
  ⟨283,284,10,.progression 18,3146103555,4149967⟩,
  ⟨284,286,10,.progression 18,3207676215,4310417⟩,
  ⟨286,287,10,.progression 18,3524170666,4842816⟩,
  ⟨287,288,10,.progression 18,3009991971,4237787⟩,
  ⟨288,290,10,.progression 18,3389705485,4891533⟩,
  ⟨290,291,10,.progression 18,2677274204,3966346⟩,
  ⟨291,320,9,.progression 18,3567818815,5441542⟩,
  ⟨320,322,9,.progression 18,2962357690,4662967⟩,
  ⟨322,323,9,.progression 18,2979454381,4836678⟩,
  ⟨323,325,9,.progression 18,3527013557,5920684⟩,
  ⟨325,326,8,.progression 18,3427776476,5971474⟩,
  ⟨326,327,8,.progression 18,3215851637,5808973⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 51626585261 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,8,.progression 18,3017442818,5655552⟩,
  ⟨328,330,8,.progression 18,3057599325,5950693⟩,
  ⟨330,331,8,.progression 18,3084683652,6246825⟩,
  ⟨331,332,8,.progression 18,3000378896,6327432⟩,
  ⟨332,334,7,.progression 18,3415781071,7500373⟩,
  ⟨334,335,7,.progression 18,3171682397,7261952⟩,
  ⟨335,336,7,.progression 18,3077573445,7354027⟩,
  ⟨336,340,7,.progression 18,2984859324,7450339⟩,
  ⟨340,341,7,.progression 18,3395823145,8845440⟩,
  ⟨341,345,7,.progression 18,3248900579,8841333⟩,
  ⟨345,349,7,.progression 18,2917181439,8302396⟩,
  ⟨349,352,7,.progression 18,3157578942,9384818⟩,
  ⟨352,384,6,.progression 18,3197368847,9932392⟩,
  ⟨384,389,6,.progression 18,2918772802,9512551⟩,
  ⟨389,394,6,.progression 18,3210466558,10933815⟩,
  ⟨394,398,6,.progression 18,3249336815,11605142⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 50236535135 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,6,.progression 17,3255098479,12160279⟩,
  ⟨402,407,6,.progression 17,3197083580,12485695⟩,
  ⟨407,411,5,.progression 17,2956385198,12056185⟩,
  ⟨411,418,5,.progression 17,3155868223,13479155⟩,
  ⟨418,452,5,.progression 17,2997525257,13385553⟩,
  ⟨452,458,5,.geometry,3308405986,14799610⟩,
  ⟨458,463,5,.geometry,2986406866,12660756⟩,
  ⟨463,470,5,.geometry,3051114050,12265267⟩,
  ⟨470,475,5,.geometry,3428939690,13050676⟩,
  ⟨475,482,5,.geometry,3087551164,11131950⟩,
  ⟨482,516,5,.geometry,3142532819,10723967⟩,
  ⟨516,522,5,.geometry,3066124366,9915120⟩,
  ⟨522,528,4,.geometry,3093092630,9474955⟩,
  ⟨528,533,4,.geometry,3400426641,9867464⟩,
  ⟨533,540,4,.geometry,2986446061,8214504⟩,
  ⟨540,546,4,.geometry,3055217511,7968597⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 50351858254 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3198344928,7903270⟩,
  ⟨581,589,4,.geometry,3200587647,7491903⟩,
  ⟨589,596,4,.geometry,3131030651,6939293⟩,
  ⟨596,604,4,.geometry,3252537181,6824123⟩,
  ⟨604,611,4,.geometry,3204183245,6369083⟩,
  ⟨611,647,4,.geometry,3081225251,5790764⟩,
  ⟨647,654,4,.geometry,3145113715,5593922⟩,
  ⟨654,662,3,.geometry,3098462258,5224591⟩,
  ⟨662,674,3,.geometry,3292045031,5259392⟩,
  ⟨674,716,3,.geometry,3170363050,4797625⟩,
  ⟨716,728,3,.geometry,3250453192,4657868⟩,
  ⟨728,769,3,.geometry,3195054755,4337643⟩,
  ⟨769,782,3,.geometry,3154427041,4052549⟩,
  ⟨782,795,3,.geometry,3294950015,4006898⟩,
  ⟨795,837,3,.geometry,3199026054,3682608⟩,
  ⟨837,852,3,.geometry,3218881628,3505066⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 51173122240 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,2,.geometry,3229429304,3326675⟩,
  ⟨866,910,2,.geometry,3214540840,3139181⟩,
  ⟨910,924,2,.geometry,3202393919,2964262⟩,
  ⟨924,968,2,.geometry,3307506747,2901931⟩,
  ⟨968,981,2,.geometry,3244956795,2696516⟩,
  ⟨981,1024,2,.geometry,3293388586,2591554⟩,
  ⟨1024,1037,2,.geometry,3189538097,2377934⟩,
  ⟨1037,1051,1,.geometry,3352869003,2366407⟩,
  ⟨1051,1097,1,.geometry,3216072852,2150461⟩,
  ⟨1097,1155,1,.geometry,3198658271,2025954⟩,
  ⟨1155,1182,1,.geometry,3312108803,1984985⟩,
  ⟨1182,1238,1,.geometry,3286810740,1864571⟩,
  ⟨1238,1291,1,.geometry,3315883856,1780716⟩,
  ⟨1291,1345,1,.geometry,3266148530,1658967⟩,
  ⟨1345,1372,1,.geometry,3374872124,1620917⟩,
  ⟨1372,1377,1,.geometry,3309098061,1501566⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 52351229125 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3298668397,1415695⟩,
  ⟨1410,1415,1,.geometry,3390252741,1373591⟩,
  ⟨1415,1420,0,.geometry,3310783502,1270154⟩,
  ⟨1420,1425,0,.geometry,3401841928,1236142⟩,
  ⟨1425,1429,0,.geometry,3326651994,1145043⟩,
  ⟨1429,1433,0,.geometry,3322770548,1082738⟩,
  ⟨1433,1439,0,.geometry,3436212262,1059782⟩,
  ⟨1439,1443,0,.geometry,3451609003,1007415⟩,
  ⟨1443,1476,0,.geometry,3412746948,941887⟩,
  ⟨1476,1480,0,.geometry,3408330470,889619⟩,
  ⟨1480,1485,0,.geometry,3377273032,833121⟩,
  ⟨1485,1490,0,.geometry,3410970321,795749⟩,
  ⟨1490,1495,0,.geometry,3485733435,767882⟩,
  ⟨1495,1499,0,.geometry,3496479995,727462⟩,
  ⟨1499,1539,0,.geometry,3440492019,675623⟩,
  ⟨1539,1544,0,.geometry,3525343242,653585⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 54512035325 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,20,.geometry,3543297967,619699⟩,
  ⟨1549,1554,20,.geometry,3543488449,586984⟩,
  ⟨1554,1600,20,.geometry,3518105836,551603⟩,
  ⟨1600,1605,20,.geometry,3576959890,530952⟩,
  ⟨1605,1610,20,.geometry,3548115011,498473⟩,
  ⟨1610,1615,20,.geometry,3553158906,472058⟩,
  ⟨1615,1666,20,.geometry,3591826599,451312⟩,
  ⟨1666,1671,20,.geometry,3615392348,429469⟩,
  ⟨1671,1676,20,.geometry,3593058092,403326⟩,
  ⟨1676,1729,20,.geometry,3653639421,387520⟩,
  ⟨1729,1734,20,.geometry,3646458961,365264⟩,
  ⟨1734,1738,20,.geometry,3397408041,321902⟩,
  ⟨1738,1739,20,.off,277999936,0⟩,
  ⟨1739,1795,20,.off,3682786552,0⟩,
  ⟨1795,1800,20,.off,3697045681,0⟩,
  ⟨1800,1856,20,.off,3726004050,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 54170364302 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3724670028,0⟩,
  ⟨1861,1920,20,.off,3808433599,0⟩,
  ⟨1920,1925,20,.off,3851616610,0⟩,
  ⟨1925,1985,20,.off,3808424256,0⟩,
  ⟨1985,1991,20,.off,3890909009,0⟩,
  ⟨1991,2051,20,.off,3898121487,0⟩,
  ⟨2051,2058,20,.off,3968234371,0⟩,
  ⟨2058,2122,20,.off,4024956575,0⟩,
  ⟨2122,2180,20,.off,3993434083,0⟩,
  ⟨2180,2184,20,.off,4092954893,0⟩,
  ⟨2184,2244,20,.off,4128884336,0⟩,
  ⟨2244,2306,20,.off,4174088708,0⟩,
  ⟨2306,2369,19,.off,4252586584,0⟩,
  ⟨2369,2433,19,.off,4241742591,0⟩,
  ⟨2433,2497,19,.off,4268908144,0⟩,
  ⟨2497,2561,19,.off,4297980095,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 64425945369 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4319742141,0⟩,
  ⟨2625,2689,19,.off,4377998129,0⟩,
  ⟨2689,2754,19,.off,4418800510,0⟩,
  ⟨2754,2819,19,.off,4458603718,0⟩,
  ⟨2819,2884,19,.off,4505562031,0⟩,
  ⟨2884,3009,19,.off,4516114447,0⟩,
  ⟨3009,3528,19,.off,2598688337,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 3079677 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 3079677 29195509313 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141571729389 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75304395739) (y := 66267333650) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 215002203606 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73430474217) (y := 141571729389) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 116053099514 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59447624388) (y := 56605475126) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 104350259957 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 52723674696) (y := 51626585261) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 220403359471 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 116053099514) (y := 104350259957) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 435405563077 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 215002203606) (y := 220403359471) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 100588393389 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 50236535135) (y := 50351858254) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 103524351365 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 51173122240) (y := 52351229125) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 204112744754 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 100588393389) (y := 103524351365) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 108682399627 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 54512035325) (y := 54170364302) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_3079677 (atoms : Atoms) : Ideal.Paid params 1023986 3079677 93621454682 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 3079677)
    (x := 64425945369) (y := 29195509313) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_3079677 (atoms : Atoms) : Ideal.Paid params 225653 3079677 202303854309 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 3079677)
    (x := 108682399627) (y := 93621454682) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_3079677 atoms)

private theorem M9948_3079677 (atoms : Atoms) : Ideal.Paid params 9948 3079677 406416599063 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 3079677)
    (x := 204112744754) (y := 202303854309) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_3079677 atoms)

private theorem M53_3079677 (atoms : Atoms) : Ideal.Paid params 53 3079677 841822162140 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 3079677)
    (x := 435405563077) (y := 406416599063) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_3079677 atoms)

private theorem budget : ticks 157552864378 ≤ params.sharpMainLo - ticks 841822162140 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 157552864378 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 841822162140) (amount := 157552864378)
    valid logRange (M53_3079677 atoms) budget

end Ideal.G615
