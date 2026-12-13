import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G637 and Blocks.VerifiedGroups.V637. -/
namespace Ideal.G637

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1450000000000000000,1502200000000000000,59,4963147⟩
def heads : Array DesignQuote := #[
  ⟨1,4,454104787579460518,151521905235978611,7856166572931798904023845⟩,
  ⟨1,5,879766849008853780,240009107112632786,7297762576326352413296660⟩,
  ⟨2,5,1132340509347758142,271427034969961685,7162975404731934294845270⟩,
  ⟨2,6,2063462790844444184,426453629943189800,6740562036610141798627077⟩,
  ⟨2,7,3327858137450293237,625698969899161674,6401187193845624750383400⟩,
  ⟨2,8,4981209307717276152,872857553690490421,6149774109167075370349882⟩,
  ⟨2,9,7079752014973694256,1170634161211107476,5969114911989445612560039⟩,
  ⟨2,10,9586938270174824999,1516468177109464717,5812878075008179230453421⟩,
  ⟨2,11,12577034844199527983,1913745004056319531,5692308365971010920492054⟩,
  ⟨2,12,16038607998165254764,2361529595435119631,5591016369172974697872433⟩,
  ⟨2,13,19955038662066670928,2859012092871654228,5500737007652819943673793⟩,
  ⟨2,14,24365246261116514961,3407566667805110953,5423689944403050265998471⟩,
  ⟨3,13,33387190401692774518,4167579823948230994,5316884010542498105285278⟩,
  ⟨3,14,41144576461987079762,5024776820367768373,5221283596955739650647393⟩,
  ⟨3,15,49868202284248651872,5968768588599619164,5140336445807293754995624⟩,
  ⟨4,15,89447774018142250489,9309246627770497689,5068122550711759638038049⟩,
  ⟨5,15,158915468811827605811,14532446918364462499,5032922799023505933630521⟩,
  ⟨6,15,280462058182992915175,22682431640984183264,5016754317477986080641837⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8686711999,160026825⟩,
  ⟨35,66,17,.progression 14,8400798220,150415501⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7640329413,126292235⟩,
  ⟨70,72,17,.progression 13,7204368983,113423771⟩,
  ⟨72,75,17,.progression 13,7006703369,107792858⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 13,6470625355,93252619⟩,
  ⟨79,80,17,.progression 12,6157784457,85190345⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 11,5738972961,74729207⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 10,5264103815,63669642⟩,
  ⟨84,85,17,.progression 10,10013904600,116135414⟩,
  ⟨85,86,16,.progression 9,9455886984,104474643⟩,
  ⟨86,87,16,.progression 9,4517815797,48045556⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87801454569 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,16,.progression 8,7912600712,75243353⟩,
  ⟨90,91,16,.progression 7,3724486533,33664545⟩,
  ⟨91,92,16,.progression 7,3670058052,32753903⟩,
  ⟨92,93,16,.progression 7,6803414494,56999719⟩,
  ⟨93,94,16,.progression 7,3250105829,26236198⟩,
  ⟨94,95,16,.progression 6,3130950539,24522973⟩,
  ⟨95,96,16,.progression 6,6005263603,45419527⟩,
  ⟨96,97,16,.progression 6,5671253859,40914621⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 5,10475637091,70773181⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2420684290,15316453⟩,
  ⟨129,130,16,.progression 5,6774949575,40552827⟩,
  ⟨130,131,16,.progression 5,6453756539,37193316⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66792751732 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 4,2037655497,11233102⟩,
  ⟨132,133,16,.progression 4,3936056440,21091768⟩,
  ⟨133,134,16,.progression 4,5639408848,29125864⟩,
  ⟨134,135,16,.progression 4,3631475991,18247319⟩,
  ⟨135,136,16,.progression 4,1747956783,8527317⟩,
  ⟨136,137,16,.progression 3,6573251652,30609502⟩,
  ⟨137,138,16,.progression 3,1550137803,6880114⟩,
  ⟨138,139,16,.progression 3,4472865948,19240978⟩,
  ⟨139,140,15,.progression 3,4284397878,17820999⟩,
  ⟨140,141,15,.progression 3,4074837874,16322396⟩,
  ⟨141,142,15,.progression 2,3897900752,15094402⟩,
  ⟨142,143,15,.progression 2,3706316078,13767560⟩,
  ⟨143,144,15,.progression 2,4715799868,16867443⟩,
  ⟨144,145,15,.progression 2,5604144280,19261904⟩,
  ⟨145,146,15,.progression 1,3182502977,10466857⟩,
  ⟨146,147,15,.progression 1,3070489023,9819925⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62389575142 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2929052856,9036190⟩,
  ⟨148,149,15,.progression 1,2787132317,8288341⟩,
  ⟨149,150,15,.progression 1,4457681986,12870265⟩,
  ⟨150,151,15,.progression 0,5090721143,14173661⟩,
  ⟨151,152,15,.progression 0,4024042221,10737060⟩,
  ⟨152,153,15,.progression 0,3861400415,9974062⟩,
  ⟨153,154,15,.progression 0,2941360068,7317992⟩,
  ⟨154,155,15,.progression 0,4198414324,10068554⟩,
  ⟨155,156,15,.progression 0,2689507472,6267873⟩,
  ⟨156,157,15,.progression 0,4457784346,10007500⟩,
  ⟨157,158,15,.progression 0,3047801794,6647882⟩,
  ⟨158,159,15,.progression 21,3510002805,7406923⟩,
  ⟨159,160,15,.progression 21,3340075690,6775350⟩,
  ⟨160,161,15,.progression 21,3714880356,7262117⟩,
  ⟨161,162,15,.progression 21,4551454517,8581618⟩,
  ⟨162,163,15,.progression 21,3852281999,7010627⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59596020324 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2765767684,4882674⟩,
  ⟨192,193,14,.progression 21,3510423973,6003914⟩,
  ⟨193,194,14,.progression 21,3353808939,5579077⟩,
  ⟨194,195,14,.progression 21,3629752822,5904182⟩,
  ⟨195,196,14,.progression 21,2290895700,3618063⟩,
  ⟨196,197,14,.progression 21,5082445044,7828303⟩,
  ⟨197,198,14,.progression 21,3113659047,4692225⟩,
  ⟨198,199,14,.progression 21,4297372460,6356283⟩,
  ⟨199,200,14,.progression 20,3139707012,4507383⟩,
  ⟨200,201,14,.progression 20,3006880588,4200269⟩,
  ⟨201,202,14,.progression 20,3152237104,4278137⟩,
  ⟨202,256,14,.progression 20,3011889238,3984139⟩,
  ⟨256,257,14,.progression 20,3920891420,5061578⟩,
  ⟨257,258,14,.progression 20,2754937774,3483066⟩,
  ⟨258,260,14,.progression 20,3571124253,4414587⟩,
  ⟨260,261,14,.progression 20,3861872586,4685918⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54543145442 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2820894512,3368242⟩,
  ⟨262,264,14,.progression 20,2896522403,3409160⟩,
  ⟨264,265,14,.progression 20,4552084875,5298137⟩,
  ⟨265,266,14,.progression 20,2828385509,3260164⟩,
  ⟨266,267,14,.progression 20,3241733851,3711582⟩,
  ⟨267,269,14,.progression 20,2577747728,2938614⟩,
  ⟨269,270,14,.progression 19,3459363720,3886590⟩,
  ⟨270,271,14,.progression 19,3453229029,3807935⟩,
  ⟨271,273,14,.progression 19,3309734795,3597575⟩,
  ⟨273,274,14,.progression 19,3443467933,3691905⟩,
  ⟨274,275,14,.progression 19,3154125517,3345611⟩,
  ⟨275,277,14,.progression 19,3151144533,3315550⟩,
  ⟨277,278,14,.progression 19,3135399128,3279031⟩,
  ⟨278,279,14,.progression 19,3120173074,3251929⟩,
  ⟨279,281,13,.progression 19,3435827230,3578129⟩,
  ⟨281,282,13,.progression 19,2853022215,2977469⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 51489573675 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,13,.progression 19,3354235174,3517139⟩,
  ⟨283,284,13,.progression 19,3111901429,3285308⟩,
  ⟨284,286,13,.progression 19,3175972020,3382559⟩,
  ⟨286,287,13,.progression 19,3493311848,3765324⟩,
  ⟨287,288,12,.progression 19,2984547346,3265907⟩,
  ⟨288,290,11,.progression 19,3360908437,3739699⟩,
  ⟨290,291,11,.progression 19,2652759345,3009277⟩,
  ⟨291,320,11,.progression 19,3535018756,4097975⟩,
  ⟨320,322,11,.progression 19,2935365214,3486358⟩,
  ⟨322,323,10,.progression 19,2951862714,3593259⟩,
  ⟨323,325,10,.progression 19,3492193313,4371056⟩,
  ⟨325,326,10,.progression 19,3393004720,4381299⟩,
  ⟨326,327,10,.progression 19,3183930064,4239104⟩,
  ⟨327,328,10,.progression 19,2988171346,4106567⟩,
  ⟨328,330,9,.progression 19,3028171686,4300898⟩,
  ⟨330,331,9,.progression 19,3053291094,4494920⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 50755681155 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,9,.progression 19,2968109643,4534260⟩,
  ⟨332,334,9,.progression 19,3378805540,5355106⟩,
  ⟨334,335,9,.progression 19,3138643722,5167196⟩,
  ⟨335,336,8,.progression 19,3044759838,5216161⟩,
  ⟨336,340,8,.progression 19,2951676692,5268991⟩,
  ⟨340,341,8,.progression 19,3356507846,6239335⟩,
  ⟨341,345,8,.progression 19,3209695381,6221284⟩,
  ⟨345,349,8,.progression 19,2880461576,5828862⟩,
  ⟨349,352,8,.progression 19,3116182686,6575711⟩,
  ⟨352,384,7,.progression 19,3152895496,6946727⟩,
  ⟨384,389,7,.progression 19,2877142222,6641352⟩,
  ⟨389,394,7,.progression 19,3163590579,7622420⟩,
  ⟨394,398,7,.progression 19,3200656351,8078763⟩,
  ⟨398,402,7,.progression 19,3205081522,8463182⟩,
  ⟨402,407,7,.progression 19,3146654761,8700220⟩,
  ⟨407,411,7,.progression 19,2910774710,8409700⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 49806907835 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3110414948,9411552⟩,
  ⟨418,452,6,.progression 18,2954388711,9346534⟩,
  ⟨452,458,6,.progression 18,3260118911,10789652⟩,
  ⟨458,463,6,.progression 18,2942185792,10185642⟩,
  ⟨463,470,6,.progression 18,3005268227,10878029⟩,
  ⟨470,475,6,.progression 18,3376615895,12794368⟩,
  ⟨475,482,6,.geometry,3039694872,11567546⟩,
  ⟨482,516,5,.geometry,3089018501,11143598⟩,
  ⟨516,522,5,.geometry,3008708262,10303101⟩,
  ⟨522,528,5,.geometry,3030383737,9845713⟩,
  ⟨528,533,5,.geometry,3331492625,10253581⟩,
  ⟨533,540,5,.geometry,2925908600,8535939⟩,
  ⟨540,546,5,.geometry,2993289581,8280411⟩,
  ⟨546,581,5,.geometry,3133518797,8212527⟩,
  ⟨581,589,5,.geometry,3135718039,7785063⟩,
  ⟨589,596,5,.geometry,3067571757,7210829⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 49560841340 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3186615448,7091153⟩,
  ⟨604,611,4,.geometry,3136529904,6618307⟩,
  ⟨611,647,4,.geometry,3010269102,6017358⟩,
  ⟨647,654,4,.geometry,3066568957,5812814⟩,
  ⟨654,662,4,.geometry,3020210892,5429030⟩,
  ⟨662,674,4,.geometry,3209903422,5465194⟩,
  ⟨674,716,4,.geometry,3092259596,4985357⟩,
  ⟨716,728,4,.geometry,3171446510,4840131⟩,
  ⟨728,769,4,.geometry,3118473608,4507376⟩,
  ⟨769,782,4,.geometry,3079945146,4211126⟩,
  ⟨782,795,4,.geometry,3218359352,4163689⟩,
  ⟨795,837,3,.geometry,3125257419,3826710⟩,
  ⟨837,852,3,.geometry,3138333208,3642220⟩,
  ⟨852,866,3,.geometry,3144348390,3456849⟩,
  ⟨866,910,3,.geometry,3132021745,3262018⟩,
  ⟨910,924,3,.geometry,3122437067,3080254⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 50049389352 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3227336645,3015484⟩,
  ⟨968,981,3,.geometry,3168791132,2802032⟩,
  ⟨981,1024,3,.geometry,3218712692,2692962⟩,
  ⟨1024,1037,3,.geometry,3119824778,2470983⟩,
  ⟨1037,1051,3,.geometry,3284057049,2459005⟩,
  ⟨1051,1097,2,.geometry,3150370734,2234609⟩,
  ⟨1097,1155,2,.geometry,3130088400,2105230⟩,
  ⟨1155,1182,2,.geometry,3237579191,2062658⟩,
  ⟨1182,1238,2,.geometry,3209249041,1937532⟩,
  ⟨1238,1291,2,.geometry,3233883584,1850396⟩,
  ⟨1291,1345,2,.geometry,3181495046,1723882⟩,
  ⟨1345,1372,2,.geometry,3283237236,1684344⟩,
  ⟨1372,1377,1,.geometry,3212615954,1560322⟩,
  ⟨1377,1410,1,.geometry,3195349622,1471091⟩,
  ⟨1410,1415,1,.geometry,3276255041,1427340⟩,
  ⟨1415,1420,1,.geometry,3198761242,1319856⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 51360425113 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,1,.geometry,3289776022,1284512⟩,
  ⟨1425,1429,1,.geometry,3220135520,1189849⟩,
  ⟨1429,1433,1,.geometry,3219588932,1125106⟩,
  ⟨1433,1439,1,.geometry,3332956189,1101251⟩,
  ⟨1439,1443,1,.geometry,3351479801,1046835⟩,
  ⟨1443,1476,1,.geometry,3317463474,978743⟩,
  ⟨1476,1480,0,.geometry,3316955101,924430⟩,
  ⟨1480,1485,0,.geometry,3279565643,865721⟩,
  ⟨1485,1490,0,.geometry,3304911961,826887⟩,
  ⟨1490,1495,0,.geometry,3369375786,797929⟩,
  ⟨1495,1499,0,.geometry,3371554851,755928⟩,
  ⟨1499,1539,0,.geometry,3309168777,702060⟩,
  ⟨1539,1544,0,.geometry,3381980121,679160⟩,
  ⟨1544,1549,0,.geometry,3390590586,643947⟩,
  ⟨1549,1554,0,.geometry,3396136226,609953⟩,
  ⟨1554,1600,0,.geometry,3377392966,573187⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 53243137454 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3439742195,551728⟩,
  ⟨1605,1610,0,.geometry,3418032002,517978⟩,
  ⟨1610,1615,0,.geometry,3429222925,490529⟩,
  ⟨1615,1666,0,.geometry,3473137490,468972⟩,
  ⟨1666,1671,0,.geometry,3502818920,446273⟩,
  ⟨1671,1676,21,.geometry,3482497234,419108⟩,
  ⟨1676,1729,21,.geometry,3532976882,402683⟩,
  ⟨1729,1734,21,.geometry,3517498256,379556⟩,
  ⟨1734,1739,21,.geometry,3536753974,361163⟩,
  ⟨1739,1795,21,.geometry,3534382409,341518⟩,
  ⟨1795,1800,21,.geometry,3538480246,323396⟩,
  ⟨1800,1856,21,.geometry,3556193790,307274⟩,
  ⟨1856,1861,21,.geometry,3544687767,289602⟩,
  ⟨1861,1920,21,.geometry,3613575789,279000⟩,
  ⟨1920,1922,21,.geometry,1052229386,78241⟩,
  ⟨1922,1925,21,.off,2590230816,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1185391 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1185391 52768117102 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1925,1985,21,.off,3590917803,0⟩,
  ⟨1985,1991,21,.off,3656636553,0⟩,
  ⟨1991,2051,21,.off,3650974767,0⟩,
  ⟨2051,2058,21,.off,3703671887,0⟩,
  ⟨2058,2122,21,.off,3743101115,0⟩,
  ⟨2122,2180,21,.off,3700105790,0⟩,
  ⟨2180,2184,21,.off,3777944166,0⟩,
  ⟨2184,2244,21,.off,3796297768,0⟩,
  ⟨2244,2306,21,.off,3822576915,0⟩,
  ⟨2306,2369,21,.off,3899359656,0⟩,
  ⟨2369,2433,21,.off,3901554853,0⟩,
  ⟨2433,2497,21,.off,3939100012,0⟩,
  ⟨2497,2561,21,.off,3978963137,0⟩,
  ⟨2561,2625,21,.off,4012596596,0⟩,
  ⟨2625,2689,21,.off,4080835803,0⟩,
  ⟨2689,2754,21,.off,4133519167,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1185391 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1185391 2587549 61388155988 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,20,.off,4183669220,0⟩,
  ⟨2819,2884,20,.off,4213172429,0⟩,
  ⟨2884,3009,20,.off,4208117792,0⟩,
  ⟨3009,3076,20,.off,4257596464,0⟩,
  ⟨3076,3203,20,.off,4315371914,0⟩,
  ⟨3203,3328,20,.off,4328718619,0⟩,
  ⟨3328,3396,20,.off,4344443930,0⟩,
  ⟨3396,3530,20,.off,4410166562,0⟩,
  ⟨3530,3531,20,.off,4425596589,0⟩,
  ⟨3531,3532,20,.off,4504033068,0⟩,
  ⟨3532,3534,20,.off,4515649027,0⟩,
  ⟨3534,3535,20,.off,4594364784,0⟩,
  ⟨3535,3536,20,.off,4633683632,0⟩,
  ⟨3536,3537,20,.off,1653389503,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4963147 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 4963147 58587973533 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 129182326874 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66792751732) (y := 62389575142) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216983781443 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87801454569) (y := 129182326874) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 114139165766 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59596020324) (y := 54543145442) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 102245254830 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 51489573675) (y := 50755681155) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 216384420596 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 114139165766) (y := 102245254830) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 433368202039 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216983781443) (y := 216384420596) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 99367749175 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 49806907835) (y := 49560841340) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 101409814465 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 50049389352) (y := 51360425113) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 200777563640 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 99367749175) (y := 101409814465) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1185391 (atoms : Atoms) : Ideal.Paid params 261220 1185391 106011254556 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1185391)
    (x := 53243137454) (y := 52768117102) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1185391_4963147 (atoms : Atoms) : Ideal.Paid params 1185391 4963147 119976129521 [] :=
  Ideal.Paid.append (o := params) (a := 1185391) (b := 2587549) (c := 4963147)
    (x := 61388155988) (y := 58587973533) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_4963147 (atoms : Atoms) : Ideal.Paid params 261220 4963147 225987384077 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1185391) (c := 4963147)
    (x := 106011254556) (y := 119976129521) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1185391 atoms) (M1185391_4963147 atoms)

private theorem M11515_4963147 (atoms : Atoms) : Ideal.Paid params 11515 4963147 426764947717 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 4963147)
    (x := 200777563640) (y := 225987384077) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_4963147 atoms)

private theorem M59_4963147 (atoms : Atoms) : Ideal.Paid params 59 4963147 860133149756 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 4963147)
    (x := 433368202039) (y := 426764947717) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_4963147 atoms)

private theorem budget : ticks 138941161094 ≤ params.sharpMainLo - ticks 860133149756 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 138941161094 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 860133149756) (amount := 138941161094)
    valid logRange (M59_4963147 atoms) budget

end Ideal.G637
