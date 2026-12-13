import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G629 and Blocks.VerifiedGroups.V629. -/
namespace Ideal.G629

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1081600000000000000,1124864000000000000,53,4256715⟩
def heads : Array DesignQuote := #[
  ⟨1,4,515672033636380073,172065149625751378,7705086448738597839203004⟩,
  ⟨1,5,999045093435019169,272549390548926395,7157420990372373973181222⟩,
  ⟨2,5,1285862532680018685,308226941258727861,7025225879732250971038033⟩,
  ⟨2,6,2343225794778258288,484271944246885890,6610935845494008348250004⟩,
  ⟨2,7,3779047078105580522,710530841786259748,6278087441917984360710904⟩,
  ⟨2,8,5656558575484059903,991199030554821631,6031509224181780903791222⟩,
  ⟨2,9,8039620403794003771,1329348002799380541,5854324242283684686053152⟩,
  ⟨2,10,10886729421367072919,1722069976553283211,5701091959815812981667232⟩,
  ⟨2,11,14282221442133774750,2173209345247169872,5582840898995452490070145⟩,
  ⟨2,12,18213112548907710766,2681704289233686206,5483496825184277494176153⟩,
  ⟨2,13,22660530469444402061,3246635150050795137,5394953605206429404647633⟩,
  ⟨2,14,27668671301068231488,3869562408435107085,5319388216228257133992439⟩,
  ⟨3,13,37913804986465707173,4732617669162213922,5214636242604217784505159⟩,
  ⟨3,14,46722932660730473662,5706032893963982318,5120874298482627356596620⟩,
  ⟨4,14,82841597990070357418,8782524085224409033,5056818606525481705871095⟩,
  ⟨5,14,144983830897667105057,13491851256564855080,5026351453800447337470075⟩,
  ⟨6,14,250882922761240111132,20641253452360054970,5012755512714820235710079⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9673040321,194967862⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8676041945,158931312⟩,
  ⟨35,66,16,.progression 13,8390348434,149354541⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 13,7630465870,125317992⟩,
  ⟨70,72,16,.progression 13,7194840812,112537960⟩,
  ⟨72,75,16,.progression 13,6997326726,107019805⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,16,.progression 11,6461659334,92494754⟩,
  ⟨79,80,16,.progression 11,6149057371,84393525⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,16,.progression 10,5730564796,74048145⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,16,.progression 9,5256056121,63148901⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73321616527 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 9,9997399086,115125604⟩,
  ⟨85,86,15,.progression 8,9439847974,103630647⟩,
  ⟨86,87,15,.progression 8,4510065874,47627987⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7898539226,74640618⟩,
  ⟨90,91,15,.progression 7,3717752183,33395735⟩,
  ⟨91,92,15,.progression 7,3663393145,32503319⟩,
  ⟨92,93,15,.progression 7,6790769651,56669369⟩,
  ⟨93,94,15,.progression 6,3243976568,26062171⟩,
  ⟨94,95,15,.progression 6,3124972913,24345041⟩,
  ⟨95,96,15,.progression 6,5993634600,45136493⟩,
  ⟨96,97,15,.progression 5,5660049052,40645814⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10454325769,70289196⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75164798035 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 5,2415606997,15243327⟩,
  ⟨129,130,15,.progression 4,6760331950,40421074⟩,
  ⟨130,131,15,.progression 4,6439543039,36986126⟩,
  ⟨131,132,15,.progression 4,2033060308,11175433⟩,
  ⟨132,133,15,.progression 4,3927040533,21004239⟩,
  ⟨133,134,15,.progression 4,5626216114,29045593⟩,
  ⟨134,135,15,.progression 4,3622840831,18217671⟩,
  ⟨135,136,15,.progression 3,1743723707,8513706⟩,
  ⟨136,137,15,.progression 3,6556839970,30451480⟩,
  ⟨137,138,15,.progression 3,1546150426,6856246⟩,
  ⟨138,139,14,.progression 3,4460885638,19197858⟩,
  ⟨139,140,14,.progression 3,4272029081,17806925⟩,
  ⟨140,141,14,.progression 2,4062928707,16267719⟩,
  ⟨141,142,14,.progression 2,3886379333,15007309⟩,
  ⟨142,143,14,.progression 2,3695214155,13707274⟩,
  ⟨143,144,14,.progression 1,4701491587,16807871⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66066992227 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5586894024,19188921⟩,
  ⟨145,146,14,.progression 1,3172545737,10444188⟩,
  ⟨146,147,14,.progression 1,3060776024,9810513⟩,
  ⟨147,148,14,.progression 1,2919647987,9042921⟩,
  ⟨148,149,14,.progression 1,2778036261,8310584⟩,
  ⟨149,150,14,.progression 0,4442929481,12864967⟩,
  ⟨150,151,14,.progression 0,5073579273,14123624⟩,
  ⟨151,152,14,.progression 0,4010230352,10717290⟩,
  ⟨152,153,14,.progression 0,3847940570,9969955⟩,
  ⟨153,154,14,.progression 0,2930911557,7328366⟩,
  ⟨154,155,14,.progression 0,4183202524,10103016⟩,
  ⟨155,156,14,.progression 0,2679602039,6300163⟩,
  ⟨156,157,14,.progression 20,4440985058,10045508⟩,
  ⟨157,158,14,.progression 20,3036094939,6631333⟩,
  ⟨158,159,14,.progression 20,3496270342,7394667⟩,
  ⟨159,160,14,.progression 20,3326706651,6776090⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59145404925 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,14,.progression 20,3699671254,7276293⟩,
  ⟨161,162,14,.progression 20,4532378627,8615615⟩,
  ⟨162,163,14,.progression 20,3835736528,7053847⟩,
  ⟨163,192,13,.progression 20,2752749874,4923059⟩,
  ⟨192,193,13,.progression 20,3493407090,6068618⟩,
  ⟨193,194,13,.progression 20,3337376014,5652988⟩,
  ⟨194,195,13,.progression 20,3611799667,5995481⟩,
  ⟨195,196,13,.progression 20,2279406990,3685981⟩,
  ⟨196,197,13,.progression 20,5056616245,8000597⟩,
  ⟨197,198,13,.progression 19,3097625733,4800671⟩,
  ⟨198,199,13,.progression 19,4274956277,6432960⟩,
  ⟨199,200,13,.progression 19,3123079360,4553465⟩,
  ⟨200,201,13,.progression 19,2990745070,4253001⟩,
  ⟨201,202,13,.progression 19,3135062950,4343634⟩,
  ⟨202,256,13,.progression 19,2995233945,4056155⟩,
  ⟨256,257,13,.progression 19,3898867338,5168127⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56205593454 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2739230773,3566416⟩,
  ⟨258,260,13,.progression 19,3550389269,4536009⟩,
  ⟨260,261,13,.progression 19,3839054826,4831018⟩,
  ⟨261,262,13,.progression 19,2803931518,3484378⟩,
  ⟨262,264,13,.progression 19,2878772918,3539591⟩,
  ⟨264,265,13,.progression 19,4523680931,5520025⟩,
  ⟨265,266,13,.progression 19,2810374176,3409904⟩,
  ⟨266,267,13,.progression 18,3220675921,3882827⟩,
  ⟨267,269,13,.progression 18,2560649817,3029398⟩,
  ⟨269,270,13,.progression 18,3435969823,4004101⟩,
  ⟨270,271,13,.progression 18,3429340734,3937372⟩,
  ⟨271,273,13,.progression 18,3286365689,3732169⟩,
  ⟨273,274,13,.progression 18,3418577762,3844569⟩,
  ⟨274,275,13,.progression 18,3130797664,3496862⟩,
  ⟨275,277,13,.progression 18,3127305677,3478009⟩,
  ⟨277,278,13,.progression 18,3111093684,3453003⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 51927956833 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,13,.progression 18,3095397728,3437295⟩,
  ⟨279,281,13,.progression 18,3408698495,3797061⟩,
  ⟨281,282,13,.progression 18,2832002737,3170926⟩,
  ⟨282,283,13,.progression 18,3331512167,3759848⟩,
  ⟨283,284,12,.progression 18,3090429218,3524406⟩,
  ⟨284,286,11,.progression 18,3152787707,3640985⟩,
  ⟨286,287,11,.progression 18,3463294826,4067536⟩,
  ⟨287,288,11,.progression 18,2957489829,3540187⟩,
  ⟨288,290,11,.progression 18,3330015037,4066463⟩,
  ⟨290,291,10,.progression 18,2629314605,3282059⟩,
  ⟨291,320,10,.progression 18,3503168618,4482557⟩,
  ⟨320,322,10,.progression 18,2908374993,3824478⟩,
  ⟨322,323,10,.progression 18,2924861415,3951758⟩,
  ⟨323,325,10,.progression 18,3462000767,4819229⟩,
  ⟨325,326,9,.progression 18,3365320905,4842549⟩,
  ⟨326,327,9,.progression 18,3157180869,4695582⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 50674752835 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,9,.progression 18,2962316976,4557960⟩,
  ⟨328,330,9,.progression 18,3001660468,4782614⟩,
  ⟨330,331,9,.progression 18,3028162301,5007387⟩,
  ⟨331,332,8,.progression 18,2943664973,5059661⟩,
  ⟨332,334,8,.progression 18,3349886187,5984571⟩,
  ⟨334,335,8,.progression 18,3110710554,5782642⟩,
  ⟨335,336,8,.progression 18,3018629140,5845017⟩,
  ⟨336,340,8,.progression 18,2927913771,5911327⟩,
  ⟨340,341,8,.progression 18,3331293405,7007470⟩,
  ⟨341,345,7,.progression 18,3185199470,6994196⟩,
  ⟨345,349,7,.progression 18,2857178930,6559130⟩,
  ⟨349,352,7,.progression 18,3089581891,7405620⟩,
  ⟨352,384,7,.progression 18,3127111384,7829345⟩,
  ⟨384,389,7,.progression 18,2855251394,7490639⟩,
  ⟨389,394,7,.progression 18,3141241687,8602396⟩,
  ⟨394,398,7,.progression 18,3180007722,9122861⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 49213753089 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,7,.progression 18,3186387098,9561977⟩,
  ⟨402,407,6,.progression 18,3127613275,9834556⟩,
  ⟨407,411,6,.progression 18,2891390410,9510151⟩,
  ⟨411,418,6,.progression 17,3087631619,10625184⟩,
  ⟨418,452,6,.progression 17,2933798844,10541205⟩,
  ⟨452,458,6,.progression 17,3239372632,12176658⟩,
  ⟨458,463,6,.progression 17,2925309488,11501718⟩,
  ⟨463,470,5,.progression 17,2986902677,12290006⟩,
  ⟨470,475,5,.geometry,3353269807,13208631⟩,
  ⟨475,482,5,.geometry,3016169650,11266682⟩,
  ⟨482,516,5,.geometry,3066401564,10853761⟩,
  ⟨516,522,5,.geometry,2988403746,10035125⟩,
  ⟨522,528,5,.geometry,3011756610,9589633⟩,
  ⟨528,533,5,.geometry,3313161094,9986892⟩,
  ⟨533,540,5,.geometry,2911746075,8313925⟩,
  ⟨540,546,5,.geometry,2980844616,8065043⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 49187520352 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,5,.geometry,3122746587,7998924⟩,
  ⟨581,589,4,.geometry,3125443970,7582579⟩,
  ⟨589,596,4,.geometry,3054034789,7023281⟩,
  ⟨596,604,4,.geometry,3168791930,6906717⟩,
  ⟨604,611,4,.geometry,3117903245,6446170⟩,
  ⟨611,647,4,.geometry,2994355506,5860851⟩,
  ⟨647,654,4,.geometry,3052397658,5661627⟩,
  ⟨654,662,4,.geometry,3008337293,5287825⟩,
  ⟨662,674,4,.geometry,3199633539,5323048⟩,
  ⟨674,716,4,.geometry,3084725657,4855692⟩,
  ⟨716,728,4,.geometry,3166241283,4714243⟩,
  ⟨728,769,4,.geometry,3115900919,4390142⟩,
  ⟨769,782,3,.geometry,3073125781,4101597⟩,
  ⟨782,795,3,.geometry,3206072022,4055395⟩,
  ⟨795,837,3,.geometry,3108769192,3727180⟩,
  ⟨837,852,3,.geometry,3123884203,3547489⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 49809846334 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,3,.geometry,3132088173,3366939⟩,
  ⟨866,910,3,.geometry,3122097844,3177175⟩,
  ⟨910,924,3,.geometry,3114917157,3000139⟩,
  ⟨924,968,3,.geometry,3222107314,2937053⟩,
  ⟨968,981,3,.geometry,3166281176,2729153⟩,
  ⟨981,1024,2,.geometry,3214842725,2622920⟩,
  ⟨1024,1037,2,.geometry,3109918302,2406715⟩,
  ⟨1037,1051,2,.geometry,3266772744,2395048⟩,
  ⟨1051,1097,2,.geometry,3132358426,2176488⟩,
  ⟨1097,1155,2,.geometry,3114226166,2050474⟩,
  ⟨1155,1182,2,.geometry,3223399513,2009010⟩,
  ⟨1182,1238,2,.geometry,3197468625,1887138⟩,
  ⟨1238,1291,1,.geometry,3222450567,1802268⟩,
  ⟨1291,1345,1,.geometry,3169863742,1679046⟩,
  ⟨1345,1372,1,.geometry,3270824054,1640536⟩,
  ⟨1372,1377,1,.geometry,3202394796,1519739⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 50919411165 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3187579623,1432829⟩,
  ⟨1410,1415,1,.geometry,3270915094,1390216⟩,
  ⟨1415,1420,1,.geometry,3196162940,1285527⟩,
  ⟨1420,1425,1,.geometry,3289930186,1251103⟩,
  ⟨1425,1429,1,.geometry,3223144770,1158902⟩,
  ⟨1429,1433,1,.geometry,3225583666,1095842⟩,
  ⟨1433,1439,1,.geometry,3342368015,1072609⟩,
  ⟨1439,1443,0,.geometry,3354803825,1019608⟩,
  ⟨1443,1476,0,.geometry,3312582554,953287⟩,
  ⟨1476,1480,0,.geometry,3303717414,900386⟩,
  ⟨1480,1485,0,.geometry,3268875618,843204⟩,
  ⟨1485,1490,0,.geometry,3296613933,805380⟩,
  ⟨1490,1495,0,.geometry,3363597305,777176⟩,
  ⟨1495,1499,0,.geometry,3368539287,736267⟩,
  ⟨1499,1539,0,.geometry,3309046500,683800⟩,
  ⟨1539,1544,0,.geometry,3384836220,661495⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 52714364581 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,0,.geometry,3396589909,627199⟩,
  ⟨1549,1554,0,.geometry,3405393560,594089⟩,
  ⟨1554,1600,0,.geometry,3389977506,558279⟩,
  ⟨1600,1605,0,.geometry,3456094017,537378⟩,
  ⟨1605,1610,0,.geometry,3437919629,504506⟩,
  ⟨1610,1615,20,.geometry,3449613787,477771⟩,
  ⟨1615,1666,20,.geometry,3482352424,456775⟩,
  ⟨1666,1671,20,.geometry,3500176515,434666⟩,
  ⟨1671,1676,20,.geometry,3473363547,408207⟩,
  ⟨1676,1729,20,.geometry,3526479679,392210⟩,
  ⟨1729,1734,20,.geometry,3513905169,369684⟩,
  ⟨1734,1739,20,.geometry,3536154420,351770⟩,
  ⟨1739,1795,20,.geometry,3536904807,332635⟩,
  ⟨1795,1800,20,.geometry,3544259918,314985⟩,
  ⟨1800,1856,20,.geometry,3565407200,299283⟩,
  ⟨1856,1858,20,.geometry,1122492538,90698⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1040000 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1040000 53343834760 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1858,1861,20,.off,2434107294,0⟩,
  ⟨1861,1920,20,.off,3630205344,0⟩,
  ⟨1920,1925,20,.off,3663871753,0⟩,
  ⟨1925,1985,20,.off,3615219742,0⟩,
  ⟨1985,1991,20,.off,3685548534,0⟩,
  ⟨1991,2051,20,.off,3684154410,0⟩,
  ⟨2051,2058,20,.off,3741842088,0⟩,
  ⟨2058,2122,20,.off,3786393899,0⟩,
  ⟨2122,2180,20,.off,3747693724,0⟩,
  ⟨2180,2184,20,.off,3831586707,0⟩,
  ⟨2184,2244,20,.off,3855428304,0⟩,
  ⟨2244,2306,20,.off,3887532296,0⟩,
  ⟨2306,2369,20,.off,3971287479,0⟩,
  ⟨2369,2433,20,.off,3979365426,0⟩,
  ⟨2433,2497,20,.off,4023687963,0⟩,
  ⟨2497,2561,20,.off,4070648878,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1040000 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1040000 2235223 59608573841 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,20,.off,4111496500,0⟩,
  ⟨2625,2689,19,.off,4160686397,0⟩,
  ⟨2689,2754,19,.off,4190507773,0⟩,
  ⟨2754,2819,19,.off,4218994998,0⟩,
  ⟨2819,2884,19,.off,4253802306,0⟩,
  ⟨2884,3009,19,.off,4253897763,0⟩,
  ⟨3009,3076,19,.off,4309347608,0⟩,
  ⟨3076,3203,19,.off,4373495684,0⟩,
  ⟨3203,3328,19,.off,4392906181,0⟩,
  ⟨3328,3396,19,.off,4414955378,0⟩,
  ⟨3396,3530,19,.off,4488059343,0⟩,
  ⟨3530,3531,19,.off,4510275633,0⟩,
  ⟨3531,3532,19,.off,4597030325,0⟩,
  ⟨3532,3533,19,.off,931472193,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4256715 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 4256715 57206928082 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141231790262 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75164798035) (y := 66066992227) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 214553406789 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73321616527) (y := 141231790262) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 115350998379 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59145404925) (y := 56205593454) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 102602709668 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 51927956833) (y := 50674752835) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 217953708047 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 115350998379) (y := 102602709668) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 432507114836 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 214553406789) (y := 217953708047) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 98401273441 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 49213753089) (y := 49187520352) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 100729257499 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 49809846334) (y := 50919411165) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 199130530940 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 98401273441) (y := 100729257499) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1040000 (atoms : Atoms) : Ideal.Paid params 225653 1040000 106058199341 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1040000)
    (x := 52714364581) (y := 53343834760) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1040000_4256715 (atoms : Atoms) : Ideal.Paid params 1040000 4256715 116815501923 [] :=
  Ideal.Paid.append (o := params) (a := 1040000) (b := 2235223) (c := 4256715)
    (x := 59608573841) (y := 57206928082) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_4256715 (atoms : Atoms) : Ideal.Paid params 225653 4256715 222873701264 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1040000) (c := 4256715)
    (x := 106058199341) (y := 116815501923) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1040000 atoms) (M1040000_4256715 atoms)

private theorem M9948_4256715 (atoms : Atoms) : Ideal.Paid params 9948 4256715 422004232204 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 4256715)
    (x := 199130530940) (y := 222873701264) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_4256715 atoms)

private theorem M53_4256715 (atoms : Atoms) : Ideal.Paid params 53 4256715 854511347040 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 4256715)
    (x := 432507114836) (y := 422004232204) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_4256715 atoms)

private theorem budget : ticks 145001199138 ≤ params.sharpMainLo - ticks 854511347040 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 145001199138 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 854511347040) (amount := 145001199138)
    valid logRange (M53_4256715 atoms) budget

end Ideal.G629
