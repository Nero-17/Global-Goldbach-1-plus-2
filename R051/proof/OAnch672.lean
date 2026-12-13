import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G672 and Blocks.VerifiedGroups.V672. -/
namespace Ideal.G672

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3369964154119870131,3410403723969308572,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,297870456653161739,99390936524483155,7856166568021790262828834⟩,
  ⟨1,5,577083881315592418,157434199980382111,7297762571765339484343452⟩,
  ⟨2,5,742759810210770671,178042819364723762,7162975400255161710226290⟩,
  ⟨2,6,1353530337119319337,279732660424960219,6740562032397372435984115⟩,
  ⟨2,7,2182911639966932620,410427828925658541,6401187189844960540439119⟩,
  ⟨2,8,3267428875460592470,572551734870659249,6149774105323541283197856⟩,
  ⟨2,9,4643969911485894050,767878581180205220,5969114908258821328302184⟩,
  ⟨2,10,6288561059306684107,994728729801481728,5812878071375201070743651⟩,
  ⟨2,11,8249917675892915609,1255322838806567758,5692308362413387363786575⟩,
  ⟨2,12,10520539788421301596,1549047563486205302,5591016365678657408281483⟩,
  ⟨2,13,13089526101245750697,1875371676476669969,5500737004214926157972490⟩,
  ⟨2,14,15982405846762708950,2235196566828431704,5423689941013309958564609⟩,
  ⟨3,13,21900358548981579037,2733727912790259563,5316884007219510208625531⟩,
  ⟨3,14,26988823114695111826,3296007090361489247,5221283593692500850758341⟩,
  ⟨3,15,32711093539520250798,3915219380293071352,5140336442594645940917437⟩,
  ⟨4,15,58673350500702539216,6106409097948672611,5068122547544244630862797⟩,
  ⟨5,15,104240749713776629094,9532572250587134395,5032922795877990343518641⟩,
  ⟨6,15,183969348537275799997,14878562409434891687,5016754314342575595019090⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8673935529,156650866⟩,
  ⟨35,66,17,.progression 14,8387993463,147025253⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7627447824,122862502⟩,
  ⟨70,72,17,.progression 14,7191440612,110012505⟩,
  ⟨72,75,17,.progression 14,6993751741,104462959⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6457609383,90131487⟩,
  ⟨79,80,17,.progression 14,6144728267,82304723⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5725859258,72307613⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 13,5250920516,61769828⟩,
  ⟨84,85,17,.progression 11,9987456851,112695329⟩,
  ⟨85,86,17,.progression 11,9430986869,101328952⟩,
  ⟨86,87,17,.progression 10,4506042620,46579003⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87586303953 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7892672891,72897602⟩,
  ⟨90,91,17,.progression 9,3715269748,32598300⟩,
  ⟨91,92,17,.progression 9,3661016745,31722690⟩,
  ⟨92,93,17,.progression 8,6787062128,55130973⟩,
  ⟨93,94,16,.progression 8,3242126357,25346656⟩,
  ⟨94,95,16,.progression 7,3122951774,23672977⟩,
  ⟨95,96,16,.progression 7,5989222827,43811976⟩,
  ⟨96,97,16,.progression 7,5655154792,39421625⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 7,10443274723,68242191⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2412553180,14762690⟩,
  ⟨129,130,16,.progression 6,6750449834,39046714⟩,
  ⟨130,131,16,.progression 5,6429182176,35695471⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66583287040 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2029436265,10767425⟩,
  ⟨132,133,16,.progression 5,3919582007,20213990⟩,
  ⟨133,134,16,.progression 5,5614626461,27907050⟩,
  ⟨134,135,16,.progression 5,3614918678,17480322⟩,
  ⟨135,136,16,.progression 5,1739658566,8167019⟩,
  ⟨136,137,16,.progression 4,6539932037,29182685⟩,
  ⟨137,138,16,.progression 4,1541777983,6562357⟩,
  ⟨138,139,16,.progression 4,4447726297,18358291⟩,
  ⟨139,140,16,.progression 4,4259772677,17009948⟩,
  ⟨140,141,16,.progression 4,4051672559,15586964⟩,
  ⟨141,142,16,.progression 3,3875968245,14377781⟩,
  ⟨142,143,16,.progression 3,3685718638,13129932⟩,
  ⟨143,144,16,.progression 3,4689911458,16106025⟩,
  ⟨144,145,16,.progression 3,5573809556,18418851⟩,
  ⟨145,146,16,.progression 2,3165557038,10024001⟩,
  ⟨146,147,16,.progression 2,3054324242,9387755⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62057073103 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 2,2913807407,8616836⟩,
  ⟨148,149,15,.progression 2,2771837955,7881051⟩,
  ⟨149,150,15,.progression 1,4432123664,12194023⟩,
  ⟨150,151,15,.progression 1,5059953567,13387637⟩,
  ⟨151,152,15,.progression 1,3998315803,10159302⟩,
  ⟨152,153,15,.progression 1,3835606058,9451241⟩,
  ⟨153,154,15,.progression 1,2920660013,6947407⟩,
  ⟨154,155,15,.progression 0,4167266100,9561653⟩,
  ⟨155,156,15,.progression 0,2668689333,5928231⟩,
  ⟨156,157,15,.progression 0,4421227122,9409055⟩,
  ⟨157,158,15,.progression 0,3021617107,6218074⟩,
  ⟨158,159,15,.progression 0,3478499475,6941566⟩,
  ⟨159,160,15,.progression 0,3308473724,6370061⟩,
  ⟨160,161,15,.progression 0,3677900345,6850505⟩,
  ⟨161,162,15,.progression 0,4503764653,8124545⟩,
  ⟨162,163,15,.progression 21,3809760562,6614954⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59124159029 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2733789279,4584245⟩,
  ⟨192,193,15,.progression 21,3469967476,5603519⟩,
  ⟨193,194,15,.progression 21,3315560957,5176377⟩,
  ⟨194,195,15,.progression 21,3588744675,5448945⟩,
  ⟨195,196,15,.progression 21,2265375833,3312493⟩,
  ⟨196,197,15,.progression 21,5026609263,7110830⟩,
  ⟨197,198,15,.progression 21,3079932752,4228243⟩,
  ⟨198,199,15,.progression 21,4251481847,5682327⟩,
  ⟨199,200,15,.progression 21,3106749891,4036162⟩,
  ⟨200,201,14,.progression 21,2974377499,3781483⟩,
  ⟨201,202,14,.progression 21,3116370880,3876030⟩,
  ⟨202,256,14,.progression 21,2975915955,3632484⟩,
  ⟨256,257,14,.progression 20,3871688005,4608462⟩,
  ⟨257,258,14,.progression 20,2718754397,3148969⟩,
  ⟨258,260,14,.progression 20,3521620021,3956067⟩,
  ⟨260,261,14,.progression 20,3805596143,4163179⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53894884688 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2777730999,2966190⟩,
  ⟨262,264,14,.progression 20,2849894340,2973589⟩,
  ⟨264,265,14,.progression 20,4475260383,4578581⟩,
  ⟨265,266,14,.progression 20,2778124645,2788050⟩,
  ⟨266,267,14,.progression 20,3181240617,3141808⟩,
  ⟨267,269,14,.progression 20,2527182997,2461040⟩,
  ⟨269,270,14,.progression 20,3388378221,3264960⟩,
  ⟨270,271,14,.progression 20,3378629557,3224540⟩,
  ⟨271,273,14,.progression 20,3234929199,3068449⟩,
  ⟨273,274,14,.progression 20,3361609849,3174911⟩,
  ⟨274,275,14,.progression 19,3075446959,2866485⟩,
  ⟨275,277,14,.progression 19,3068812105,2812801⟩,
  ⟨277,278,14,.progression 19,3049379363,2752256⟩,
  ⟨278,279,14,.progression 19,3030454457,2700990⟩,
  ⟨279,281,14,.progression 19,3332866527,2938652⟩,
  ⟨281,282,14,.progression 19,2765597967,2420278⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50323671765 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3248907757,2827427⟩,
  ⟨283,284,14,.progression 19,3011845718,2613531⟩,
  ⟨284,286,14,.progression 19,3071422297,2663671⟩,
  ⟨286,287,14,.progression 19,3375262827,2932766⟩,
  ⟨287,288,14,.progression 19,2883508929,2516769⟩,
  ⟨288,290,14,.progression 19,3248040502,2853673⟩,
  ⟨290,291,13,.progression 19,2565877330,2274435⟩,
  ⟨291,320,13,.progression 19,3419988277,3068141⟩,
  ⟨320,322,13,.progression 19,2840512901,2585922⟩,
  ⟨322,323,13,.progression 19,2857786956,2642962⟩,
  ⟨323,325,13,.progression 19,3384122048,3188227⟩,
  ⟨325,326,13,.progression 19,3291465734,3168970⟩,
  ⟨326,327,12,.progression 19,3089677125,3043457⟩,
  ⟨327,328,11,.progression 19,2900003940,2927886⟩,
  ⟨328,330,11,.progression 19,2937045584,3046522⟩,
  ⟨330,331,11,.progression 19,2961369761,3163913⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49132355958 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2878712072,3172827⟩,
  ⟨332,334,10,.progression 19,3276551520,3727318⟩,
  ⟨334,335,10,.progression 19,3041504656,3578596⟩,
  ⟨335,336,10,.progression 19,2950338932,3595666⟩,
  ⟨336,340,10,.progression 19,2860515677,3616278⟩,
  ⟨340,341,10,.progression 19,3253273088,4265578⟩,
  ⟨341,345,9,.progression 19,3111340694,4237682⟩,
  ⟨345,349,9,.progression 19,2790353744,3956805⟩,
  ⟨349,352,9,.progression 19,3016697200,4450291⟩,
  ⟨352,384,9,.progression 19,3052680064,4688309⟩,
  ⟨384,389,9,.progression 19,2786617318,4470062⟩,
  ⟨389,394,8,.progression 19,3063484853,5118757⟩,
  ⟨394,398,8,.progression 19,3097609244,5413092⟩,
  ⟨398,402,8,.progression 19,3100104352,5659524⟩,
  ⟨402,407,8,.progression 19,3041727517,5807447⟩,
  ⟨407,411,8,.progression 19,2811999226,5604648⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48204873037 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,8,.progression 19,3002860078,6262853⟩,
  ⟨418,452,7,.progression 19,2851376467,6216437⟩,
  ⟨452,458,7,.progression 19,3145035068,7184209⟩,
  ⟨458,463,7,.progression 19,2837004293,6788733⟩,
  ⟨463,470,7,.progression 19,2896442932,7256554⟩,
  ⟨470,475,7,.progression 18,3252676403,8541121⟩,
  ⟨475,482,7,.progression 18,2926578548,8031147⟩,
  ⟨482,516,7,.progression 18,2976271709,8541555⟩,
  ⟨516,522,7,.progression 18,2901508991,8699561⟩,
  ⟨522,528,6,.progression 18,2922795387,9166457⟩,
  ⟨528,533,6,.geometry,3212192364,10454446⟩,
  ⟨533,540,6,.geometry,2820209543,8703157⟩,
  ⟨540,546,6,.geometry,2884182281,8442622⟩,
  ⟨546,581,6,.geometry,3018224111,8373408⟩,
  ⟨581,589,6,.geometry,3019222019,7937571⟩,
  ⟨589,596,5,.geometry,2949463599,7352088⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47743995712 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3058163069,7230067⟩,
  ⟨604,611,5,.geometry,3006908966,6747958⟩,
  ⟨611,647,5,.geometry,2885545351,6135237⟩,
  ⟨647,654,5,.geometry,2939178491,5926686⟩,
  ⟨654,662,5,.geometry,2894404190,5535384⟩,
  ⟨662,674,5,.geometry,3075808438,5572255⟩,
  ⟨674,716,5,.geometry,2962689954,5083019⟩,
  ⟨716,728,5,.geometry,3038141783,4934948⟩,
  ⟨728,769,5,.geometry,2986973428,4595674⟩,
  ⟨769,782,4,.geometry,2948053995,4293621⟩,
  ⟨782,795,4,.geometry,3074189248,4245255⟩,
  ⟨795,837,4,.geometry,2979481906,3901674⟩,
  ⟨837,852,4,.geometry,2992482275,3713570⟩,
  ⟨852,866,4,.geometry,2998778663,3524568⟩,
  ⟨866,910,4,.geometry,2987600377,3325920⟩,
  ⟨910,924,4,.geometry,2979055637,3140595⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 47885362202 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3079777603,3074556⟩,
  ⟨968,981,4,.geometry,3024567273,2856923⟩,
  ⟨981,1024,4,.geometry,3072910162,2745717⟩,
  ⟨1024,1037,4,.geometry,2979188695,2519389⟩,
  ⟨1037,1051,3,.geometry,3129957907,2507176⟩,
  ⟨1051,1097,3,.geometry,3000934108,2278384⟩,
  ⟨1097,1155,3,.geometry,2983313891,2146471⟩,
  ⟨1155,1182,3,.geometry,3087623955,2103065⟩,
  ⟨1182,1238,3,.geometry,3062503803,1975487⟩,
  ⟨1238,1291,3,.geometry,3087988785,1886645⟩,
  ⟨1291,1345,3,.geometry,3040008853,1757653⟩,
  ⟨1345,1372,3,.geometry,3139418676,1717340⟩,
  ⟨1372,1377,3,.geometry,3076394504,1590888⟩,
  ⟨1377,1410,2,.geometry,3061344202,1499910⟩,
  ⟨1410,1415,2,.geometry,3135160238,1455301⟩,
  ⟨1415,1420,2,.geometry,3057322284,1345711⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49051875555 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3140332801,1309676⟩,
  ⟨1425,1429,2,.geometry,3069829642,1213157⟩,
  ⟨1429,1433,2,.geometry,3065101212,1147146⟩,
  ⟨1433,1439,2,.geometry,3168509857,1122825⟩,
  ⟨1439,1443,1,.geometry,3179795764,1067342⟩,
  ⟨1443,1476,1,.geometry,3139844527,997916⟩,
  ⟨1476,1480,1,.geometry,3131509223,942539⟩,
  ⟨1480,1485,1,.geometry,3098551507,882680⟩,
  ⟨1485,1490,1,.geometry,3124912438,843085⟩,
  ⟨1490,1495,1,.geometry,3188478266,813560⟩,
  ⟨1495,1499,1,.geometry,3193234000,770736⟩,
  ⟨1499,1539,1,.geometry,3136907693,715813⟩,
  ⟨1539,1544,1,.geometry,3208826077,692464⟩,
  ⟨1544,1549,1,.geometry,3220040815,656562⟩,
  ⟨1549,1554,1,.geometry,3228458816,621902⟩,
  ⟨1554,1600,0,.geometry,3205081005,584416⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50513795462 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3256393147,562536⟩,
  ⟨1605,1610,0,.geometry,3227752861,528125⟩,
  ⟨1610,1615,0,.geometry,3229836048,500139⟩,
  ⟨1615,1666,0,.geometry,3262370465,478159⟩,
  ⟨1666,1671,0,.geometry,3281036271,455016⟩,
  ⟨1671,1676,0,.geometry,3257934629,427318⟩,
  ⟨1676,1729,0,.geometry,3309889030,410572⟩,
  ⟨1729,1734,0,.geometry,3300296305,386991⟩,
  ⟨1734,1739,0,.geometry,3323502397,368238⟩,
  ⟨1739,1795,0,.geometry,3326593978,348208⟩,
  ⟨1795,1800,0,.geometry,3335993165,329731⟩,
  ⟨1800,1856,0,.geometry,3358487129,313294⟩,
  ⟨1856,1861,0,.geometry,3353560205,295275⟩,
  ⟨1861,1920,21,.geometry,3422180151,284465⟩,
  ⟨1920,1925,21,.geometry,3441598338,270861⟩,
  ⟨1925,1985,21,.geometry,3383439471,252165⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 53077074683 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3436104187,242401⟩,
  ⟨1991,2051,21,.geometry,3421199948,228349⟩,
  ⟨2051,2058,21,.geometry,3460553896,218491⟩,
  ⟨2058,2120,21,.geometry,3121455887,186860⟩,
  ⟨2120,2122,21,.off,365123030,0⟩,
  ⟨2122,2180,21,.off,3436210300,0⟩,
  ⟨2180,2184,21,.off,3497266277,0⟩,
  ⟨2184,2244,21,.off,3502638991,0⟩,
  ⟨2244,2306,21,.off,3514849911,0⟩,
  ⟨2306,2369,21,.off,3572855574,0⟩,
  ⟨2369,2433,21,.off,3561883166,0⟩,
  ⟨2433,2497,21,.off,3582761709,0⟩,
  ⟨2497,2561,21,.off,3605147064,0⟩,
  ⟨2561,2625,21,.off,3621310378,0⟩,
  ⟨2625,2689,21,.off,3667949760,0⟩,
  ⟨2689,2754,21,.off,3699847095,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 53068033274 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3730802177,0⟩,
  ⟨2819,2884,21,.off,3767621771,0⟩,
  ⟨2884,3009,21,.off,3773903317,0⟩,
  ⟨3009,3076,21,.off,3829556670,0⟩,
  ⟨3076,3203,21,.off,3893288624,0⟩,
  ⟨3203,3328,21,.off,3917529647,0⟩,
  ⟨3328,3396,21,.off,3944380539,0⟩,
  ⟨3396,3530,21,.off,4017125039,0⟩,
  ⟨3530,3531,21,.off,4044656539,0⟩,
  ⟨3531,3532,20,.off,4104861675,0⟩,
  ⟨3532,3534,20,.off,4099841694,0⟩,
  ⟨3534,3535,20,.off,4155124205,0⟩,
  ⟨3535,3536,20,.off,4173918881,0⟩,
  ⟨3536,3538,20,.off,4226137443,0⟩,
  ⟨3538,3539,20,.off,4250853919,0⟩,
  ⟨3539,3541,20,.off,4264908884,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 64194511024 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4331008452,0⟩,
  ⟨3542,3543,20,.off,4353155280,0⟩,
  ⟨3543,3544,20,.off,1280506165,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 9964669897 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154169590993 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87586303953) (y := 66583287040) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121181232132 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62057073103) (y := 59124159029) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275350823125 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154169590993) (y := 121181232132) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104218556453 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53894884688) (y := 50323671765) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 97337228995 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 49132355958) (y := 48204873037) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 201555785448 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104218556453) (y := 97337228995) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 476906608573 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275350823125) (y := 201555785448) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95629357914 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47743995712) (y := 47885362202) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 99565671017 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 49051875555) (y := 50513795462) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 195195028931 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95629357914) (y := 99565671017) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 106145107957 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 53077074683) (y := 53068033274) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 74159180921 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 64194511024) (y := 9964669897) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 180304288878 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 106145107957) (y := 74159180921) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 375499317809 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 195195028931) (y := 180304288878) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 852405926382 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 476906608573) (y := 375499317809) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 146986865464 ≤ params.sharpMainLo - ticks 852405926382 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 146986865464 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 852405926382) (amount := 146986865464)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G672
