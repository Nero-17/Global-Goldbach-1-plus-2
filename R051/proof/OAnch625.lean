import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G625 and Blocks.VerifiedGroups.V625. -/
namespace Ideal.G625

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨948989263872000000,986948834426880000,53,3628001⟩
def heads : Array DesignQuote := #[
  ⟨1,4,550524018431663023,183694268743389902,7705086449833898324117927⟩,
  ⟨1,5,1066566118437262555,290969793140776393,7157420991389822217746800⟩,
  ⟨2,5,1372768274969398028,329058631016702383,7025225880730907295519287⟩,
  ⟨2,6,2501594027510765158,517001733732011244,6610935846433772137466990⟩,
  ⟨2,7,4034456099887742771,758552465071744422,6278087442810432779715572⟩,
  ⟨2,8,6038860268455894542,1058189769938601786,6031509225039177510820421⟩,
  ⟨2,9,8582982672238289030,1419192729096211315,5854324243115893931735562⟩,
  ⟨2,10,11622515156949278782,1838457036511704819,5701091960626239812005145⟩,
  ⟨2,11,15247493420113098977,2320086911090185089,5582840899789069587627001⟩,
  ⟨2,12,19444056019681692223,2862948769511134531,5483496825963772542234574⟩,
  ⟨2,13,24192055190782145946,3466060797682361824,5394953605973337776044750⟩,
  ⟨2,14,29538674049143623231,4131088942301517686,5319388216984423665211484⟩,
  ⟨3,13,40476230833656041357,5052474274248334313,5214636243345493517513240⟩,
  ⟨3,14,49880728369464656155,6091678310002024225,5120874299210574556103334⟩,
  ⟨4,14,88440493973134739486,9376095874530653736,5056818607244323202160979⟩,
  ⟨5,14,154782644555430532846,14403705549670192881,5026351454514957839244101⟩,
  ⟨6,14,267838985917959609183,22036304080897898221,5012755513427398034851495⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9675279153,195586922⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8678296602,159558889⟩,
  ⟨35,66,16,.progression 13,8392608127,149984790⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 13,7632739298,125955656⟩,
  ⟨70,72,16,.progression 13,7197122604,113180175⟩,
  ⟨72,75,16,.progression 12,6999612675,107623084⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,16,.progression 11,6463956785,92908853⟩,
  ⟨79,80,16,.progression 10,6151362012,84802675⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,16,.progression 10,5732879718,74397203⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 9,5257783825,63436988⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73349076034 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 9,10000194209,115705484⟩,
  ⟨85,86,15,.progression 8,9442653789,104097520⟩,
  ⟨86,87,15,.progression 8,4511473044,47862775⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7901378513,75013159⟩,
  ⟨90,91,15,.progression 7,3719177431,33583422⟩,
  ⟨91,92,15,.progression 7,3664819841,32691360⟩,
  ⟨92,93,15,.progression 6,6793637133,56975750⟩,
  ⟨93,94,15,.progression 6,3245414576,26207075⟩,
  ⟨94,95,15,.progression 6,3126414441,24490628⟩,
  ⟨95,96,15,.progression 5,5996525541,45415921⟩,
  ⟨96,97,15,.progression 5,5662950624,40861044⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10460158865,70723997⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75198426142 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 5,2417072660,15353099⟩,
  ⟨129,130,15,.progression 4,6764748348,40653580⟩,
  ⟨130,131,15,.progression 4,6443973046,37220053⟩,
  ⟨131,132,15,.progression 4,2034542043,11253939⟩,
  ⟨132,133,15,.progression 4,3930010563,21161932⟩,
  ⟨133,134,15,.progression 4,5630684059,29283479⟩,
  ⟨134,135,15,.progression 3,3625825976,18367096⟩,
  ⟨135,136,15,.progression 3,1745219846,8566665⟩,
  ⟨136,137,15,.progression 3,6562847644,30664965⟩,
  ⟨137,138,14,.progression 3,1547351971,6910006⟩,
  ⟨138,139,14,.progression 3,4463602568,19359922⟩,
  ⟨139,140,14,.progression 2,4274753887,17933301⟩,
  ⟨140,141,14,.progression 2,4065662631,16367886⟩,
  ⟨141,142,14,.progression 2,3889121343,15108040⟩,
  ⟨142,143,14,.progression 2,3697965334,13808645⟩,
  ⟨143,144,14,.progression 1,4705171189,16924358⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66117490074 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5591508861,19335476⟩,
  ⟨145,146,14,.progression 1,3175324637,10532739⟩,
  ⟨146,147,14,.progression 1,3063561488,9899469⟩,
  ⟨147,148,14,.progression 1,2922442049,9132407⟩,
  ⟨148,149,14,.progression 0,2780839387,8373332⟩,
  ⟨149,150,14,.progression 0,4447613909,12956316⟩,
  ⟨150,151,14,.progression 0,5079218672,14233948⟩,
  ⟨151,152,14,.progression 0,4014945933,10809854⟩,
  ⟨152,153,14,.progression 0,3852668741,10063010⟩,
  ⟨153,154,14,.progression 0,2934706060,7403277⟩,
  ⟨154,155,14,.progression 0,4188912468,10216094⟩,
  ⟨155,156,14,.progression 0,2683418427,6375929⟩,
  ⟨156,157,14,.progression 20,4447686992,10119965⟩,
  ⟨157,158,14,.progression 20,3040895449,6684826⟩,
  ⟨158,159,14,.progression 20,3502046097,7459208⟩,
  ⟨159,160,14,.progression 20,3332500685,6841052⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59218726757 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,14,.progression 20,3706451541,7352557⟩,
  ⟨161,162,14,.progression 20,4541122851,8714285⟩,
  ⟨162,163,13,.progression 20,3841454352,7142112⟩,
  ⟨163,192,13,.progression 20,2756271708,4989631⟩,
  ⟨192,193,13,.progression 20,3498118497,6157937⟩,
  ⟨193,194,13,.progression 20,3342101894,5742820⟩,
  ⟨194,195,13,.progression 20,3617130099,6097033⟩,
  ⟨195,196,13,.progression 20,2282973661,3754147⟩,
  ⟨196,197,13,.progression 20,5064966561,8160648⟩,
  ⟨197,198,13,.progression 19,3103011047,4859164⟩,
  ⟨198,199,13,.progression 19,4282758663,6517954⟩,
  ⟨199,200,13,.progression 19,3129101753,4619283⟩,
  ⟨200,201,13,.progression 19,2996784757,4319188⟩,
  ⟨201,202,13,.progression 19,3141727795,4416893⟩,
  ⟨202,256,13,.progression 19,3001918895,4129842⟩,
  ⟨256,257,13,.progression 19,3908011149,5269206⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56306147923 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2745955177,3640945⟩,
  ⟨258,260,13,.progression 19,3559589571,4638293⟩,
  ⟨260,261,13,.progression 19,3849514070,4947629⟩,
  ⟨261,262,13,.progression 19,2811953910,3574065⟩,
  ⟨262,264,13,.progression 19,2887439513,3636756⟩,
  ⟨264,265,13,.progression 19,4537960457,5680540⟩,
  ⟨265,266,13,.progression 19,2819716570,3515220⟩,
  ⟨266,267,13,.progression 18,3231920633,3963583⟩,
  ⟨267,269,13,.progression 18,2570049275,3097106⟩,
  ⟨269,270,13,.progression 18,3449165661,4099412⟩,
  ⟨270,271,13,.progression 18,3443208835,4037847⟩,
  ⟨271,273,13,.progression 18,3300272499,3833194⟩,
  ⟨273,274,13,.progression 18,3433796147,3955452⟩,
  ⟨274,275,13,.progression 18,3145425373,3603743⟩,
  ⟨275,277,13,.progression 18,3142613142,3590160⟩,
  ⟨277,278,13,.progression 18,3127087189,3570513⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 52119052480 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,13,.progression 18,3112079436,3560196⟩,
  ⟨279,281,13,.progression 18,3428005825,3939712⟩,
  ⟨281,282,12,.progression 18,2848546068,3295222⟩,
  ⟨282,283,12,.progression 18,3348931632,3913706⟩,
  ⟨283,284,11,.progression 18,3105519823,3674263⟩,
  ⟨284,286,11,.progression 18,3166458852,3801351⟩,
  ⟨286,287,11,.progression 18,3479087785,4253258⟩,
  ⟨287,288,11,.progression 18,2971665190,3707301⟩,
  ⟨288,290,10,.progression 18,3345631438,4264113⟩,
  ⟨290,291,10,.progression 18,2640803600,3445984⟩,
  ⟨291,320,10,.progression 18,3519232694,4712287⟩,
  ⟨320,322,10,.progression 18,2922387682,4025343⟩,
  ⟨322,323,10,.progression 18,2939617874,4163746⟩,
  ⟨323,325,9,.progression 18,3479525380,5083089⟩,
  ⟨325,326,9,.progression 18,3380618065,5112990⟩,
  ⟨326,327,9,.progression 18,3172234992,4962301⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 50926261198 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,9,.progression 18,2977125973,4820894⟩,
  ⟨328,330,9,.progression 18,3017387409,5062434⟩,
  ⟨330,331,8,.progression 18,3042431126,5304301⟩,
  ⟨331,332,8,.progression 18,2957251117,5363362⟩,
  ⟨332,334,8,.progression 18,3366097645,6347690⟩,
  ⟨334,335,8,.progression 18,3126499806,6137019⟩,
  ⟨335,336,8,.progression 18,3034702876,6206509⟩,
  ⟨336,340,8,.progression 18,2944273916,6280006⟩,
  ⟨340,341,7,.progression 18,3347529723,7447766⟩,
  ⟨341,345,7,.progression 18,3200459434,7436688⟩,
  ⟨345,349,7,.progression 18,2871552873,6976739⟩,
  ⟨349,352,7,.progression 18,3105870972,7879748⟩,
  ⟨352,384,7,.progression 18,3144387893,8333142⟩,
  ⟨384,389,7,.progression 18,2871829048,7974999⟩,
  ⟨389,394,7,.progression 18,3160323209,9160901⟩,
  ⟨394,398,7,.progression 18,3200285547,9717506⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 49478458271 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,6,.progression 18,3203806434,10187403⟩,
  ⟨402,407,6,.progression 18,3144255282,10479862⟩,
  ⟨407,411,6,.progression 17,2907500620,10123019⟩,
  ⟨411,418,6,.progression 17,3105683804,11308869⟩,
  ⟨418,452,6,.progression 17,2951757920,11222585⟩,
  ⟨452,458,6,.progression 17,3260168953,12967148⟩,
  ⟨458,463,5,.progression 17,2940788731,12251286⟩,
  ⟨463,470,5,.geometry,3002284878,12374651⟩,
  ⟨470,475,5,.geometry,3371396959,13167065⟩,
  ⟨475,482,5,.geometry,3033269498,11231227⟩,
  ⟨482,516,5,.geometry,3084639240,10819605⟩,
  ⟨516,522,5,.geometry,3007022164,10003545⟩,
  ⟨522,528,5,.geometry,3031413261,9559455⟩,
  ⟨528,533,5,.geometry,3335835020,9955464⟩,
  ⟨533,540,5,.geometry,2932620048,8287762⟩,
  ⟨540,546,5,.geometry,3003212489,8039663⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 49487633910 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3143830421,7973752⟩,
  ⟨581,589,4,.geometry,3143445066,7558717⟩,
  ⟨589,596,4,.geometry,3072479586,7001179⟩,
  ⟨596,604,4,.geometry,3188853582,6884982⟩,
  ⟨604,611,4,.geometry,3138572111,6425884⟩,
  ⟨611,647,4,.geometry,3015165648,5842407⟩,
  ⟨647,654,4,.geometry,3074608318,5643810⟩,
  ⟨654,662,4,.geometry,3031245091,5271185⟩,
  ⟨662,674,4,.geometry,3225144898,5306296⟩,
  ⟨674,716,4,.geometry,3110471789,4840411⟩,
  ⟨716,728,3,.geometry,3192349328,4699407⟩,
  ⟨728,769,3,.geometry,3135264774,4376327⟩,
  ⟨769,782,3,.geometry,3092601961,4088690⟩,
  ⟨782,795,3,.geometry,3227363252,4042633⟩,
  ⟨795,837,3,.geometry,3130390738,3715450⟩,
  ⟨837,852,3,.geometry,3146641377,3536325⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 50155635395 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,3,.geometry,3155987810,3356343⟩,
  ⟨866,910,3,.geometry,3147038215,3167177⟩,
  ⟨910,924,3,.geometry,3140957952,2990697⟩,
  ⟨924,968,3,.geometry,3250283785,2927811⟩,
  ⟨968,981,2,.geometry,3188782700,2720564⟩,
  ⟨981,1024,2,.geometry,3233658833,2614666⟩,
  ⟨1024,1037,2,.geometry,3128991677,2399141⟩,
  ⟨1037,1051,2,.geometry,3287780992,2387511⟩,
  ⟨1051,1097,2,.geometry,3153463819,2169639⟩,
  ⟨1097,1155,2,.geometry,3136204112,2044022⟩,
  ⟨1155,1182,2,.geometry,3247236406,2002687⟩,
  ⟨1182,1238,1,.geometry,3219481988,1881199⟩,
  ⟨1238,1291,1,.geometry,3244833043,1796597⟩,
  ⟨1291,1345,1,.geometry,3192929312,1673762⟩,
  ⟨1345,1372,1,.geometry,3295749362,1635373⟩,
  ⟨1372,1377,1,.geometry,3227956171,1514957⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 51288618323 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3214191572,1428320⟩,
  ⟨1410,1415,1,.geometry,3299503107,1385841⟩,
  ⟨1415,1420,1,.geometry,3225371338,1281482⟩,
  ⟨1420,1425,1,.geometry,3321370870,1247166⟩,
  ⟨1425,1429,1,.geometry,3255336950,1155255⟩,
  ⟨1429,1433,0,.geometry,3258074287,1092394⟩,
  ⟨1433,1439,0,.geometry,3366174654,1069233⟩,
  ⟨1439,1443,0,.geometry,3377994057,1016399⟩,
  ⟨1443,1476,0,.geometry,3336577505,950287⟩,
  ⟨1476,1480,0,.geometry,3328778068,897553⟩,
  ⟨1480,1485,0,.geometry,3294842836,840551⟩,
  ⟨1485,1490,0,.geometry,3324008657,802845⟩,
  ⟨1490,1495,0,.geometry,3392855711,774730⟩,
  ⟨1495,1499,0,.geometry,3399188212,733950⟩,
  ⟨1499,1539,0,.geometry,3340535023,681649⟩,
  ⟨1539,1544,0,.geometry,3418495478,659414⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 53169315394 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,0,.geometry,3431889544,625225⟩,
  ⟨1549,1554,0,.geometry,3442361260,592219⟩,
  ⟨1554,1600,0,.geometry,3428416008,556523⟩,
  ⟨1600,1605,0,.geometry,3496994618,535687⟩,
  ⟨1605,1610,20,.geometry,3472984791,502918⟩,
  ⟨1610,1615,20,.geometry,3474418610,476268⟩,
  ⟨1615,1666,20,.geometry,3508577586,455337⟩,
  ⟨1666,1671,20,.geometry,3527777124,433299⟩,
  ⟨1671,1676,20,.geometry,3502037057,406923⟩,
  ⟨1676,1729,20,.geometry,3556941520,390976⟩,
  ⟨1729,1734,20,.geometry,3545659185,368521⟩,
  ⟨1734,1739,20,.geometry,3569576093,350663⟩,
  ⟨1739,1795,20,.geometry,3571851610,331589⟩,
  ⟨1795,1800,20,.geometry,3580860618,313994⟩,
  ⟨1800,1802,20,.geometry,1491059691,125418⟩,
  ⟨1802,1856,20,.off,2111940385,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 52719811260 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3597443307,0⟩,
  ⟨1861,1920,20,.off,3672900938,0⟩,
  ⟨1920,1925,20,.off,3708847104,0⟩,
  ⟨1925,1985,20,.off,3661502985,0⟩,
  ⟨1985,1991,20,.off,3734743806,0⟩,
  ⟨1991,2051,20,.off,3735411443,0⟩,
  ⟨2051,2058,20,.off,3796075650,0⟩,
  ⟨2058,2122,20,.off,3843542947,0⟩,
  ⟨2122,2180,20,.off,3806562227,0⟩,
  ⟨2180,2184,20,.off,3894198945,0⟩,
  ⟨2184,2244,20,.off,3920936254,0⟩,
  ⟨2244,2306,20,.off,3956178517,0⟩,
  ⟨2306,2369,20,.off,4044122398,0⟩,
  ⟨2369,2433,20,.off,4055137710,0⟩,
  ⟨2433,2497,20,.off,4103178153,0⟩,
  ⟨2497,2561,19,.off,4148417884,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 61679200268 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4163161970,0⟩,
  ⟨2625,2689,19,.off,4212744661,0⟩,
  ⟨2689,2754,19,.off,4245196599,0⟩,
  ⟨2754,2819,19,.off,4276394632,0⟩,
  ⟨2819,2884,19,.off,4314112783,0⟩,
  ⟨2884,3009,19,.off,4316713264,0⟩,
  ⟨3009,3076,19,.off,4375595104,0⟩,
  ⟨3076,3203,19,.off,4443453298,0⟩,
  ⟨3203,3328,19,.off,4465997231,0⟩,
  ⟨3328,3529,19,.off,4162442130,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 3628001 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 3628001 42975811672 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141315916216 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75198426142) (y := 66117490074) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 214664992250 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73349076034) (y := 141315916216) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 115524874680 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59218726757) (y := 56306147923) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 103045313678 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 52119052480) (y := 50926261198) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 218570188358 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 115524874680) (y := 103045313678) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 433235180608 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 214664992250) (y := 218570188358) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 98966092181 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 49478458271) (y := 49487633910) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 101444253718 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 50155635395) (y := 51288618323) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 200410345899 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 98966092181) (y := 101444253718) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 105889126654 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 53169315394) (y := 52719811260) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_3628001 (atoms : Atoms) : Ideal.Paid params 1023986 3628001 104655011940 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 3628001)
    (x := 61679200268) (y := 42975811672) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_3628001 (atoms : Atoms) : Ideal.Paid params 225653 3628001 210544138594 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 3628001)
    (x := 105889126654) (y := 104655011940) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_3628001 atoms)

private theorem M9948_3628001 (atoms : Atoms) : Ideal.Paid params 9948 3628001 410954484493 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 3628001)
    (x := 200410345899) (y := 210544138594) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_3628001 atoms)

private theorem M53_3628001 (atoms : Atoms) : Ideal.Paid params 53 3628001 844189665101 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 3628001)
    (x := 433235180608) (y := 410954484493) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_3628001 atoms)

private theorem budget : ticks 155289937355 ≤ params.sharpMainLo - ticks 844189665101 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 155289937355 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 844189665101) (amount := 155289937355)
    valid logRange (M53_3628001 atoms) budget

end Ideal.G625
