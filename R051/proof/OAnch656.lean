import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G656 and Blocks.VerifiedGroups.V656. -/
namespace Ideal.G656

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2538744221190721265,2599674082499298575,59,5632742⟩
def heads : Array DesignQuote := #[
  ⟨1,4,343186820183319475,114511723050583393,7856166569445957017459841⟩,
  ⟨1,5,664878230528870098,181385367089309915,7297762573088278700042352⟩,
  ⟨2,5,855759178060351392,205129267669352141,7162975401553666692389855⟩,
  ⟨2,6,1559448953418235621,322289637857424422,6740562033619302275550332⟩,
  ⟨2,7,2515007738958255314,472868045333388411,6401187191005368470568152⟩,
  ⟨2,8,3764517426821604493,659656584275061214,6149774106438373021229321⟩,
  ⟨2,9,5350477801207067976,884699375007119943,5969114909340903146872270⟩,
  ⟨2,10,7245267949468793396,1146061248647422489,5812878072428960258039080⟩,
  ⟨2,11,9505014513599291239,1446300701886231062,5692308363445289660748506⟩,
  ⟨2,12,12121076516801187234,1784711079147724696,5591016366692197480739801⟩,
  ⟨2,13,15080894201036449940,2160680335079692485,5500737005212100377681541⟩,
  ⟨2,14,18413880675124261539,2575246991069673789,5423689941996517078034169⟩,
  ⟨3,13,25232157939826202480,3149622134488841508,5316884008183355536464347⟩,
  ⟨3,14,31094753362013829672,3797443351499768330,5221283594639015724934382⟩,
  ⟨3,15,37687578363715656638,4510859169215664462,5140336443526486706483701⟩,
  ⟨4,15,67599589425922993481,7035404352846723217,5068122548462994453452900⟩,
  ⟨5,15,120099360562159743541,10982804988964126036,5032922796790359151187497⟩,
  ⟨6,15,211957427110741260517,17142104477507727982,5016754315252013378545798⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8677641393,157630076⟩,
  ⟨35,66,17,.progression 14,8391707532,148008607⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7631184178,123857309⟩,
  ⟨70,72,17,.progression 14,7195190536,111014342⟩,
  ⟨72,75,17,.progression 14,6997508410,105468221⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6461384716,91146364⟩,
  ⟨79,80,17,.progression 13,6148515264,83230044⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5729662938,73165892⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 11,5254744382,62429811⟩,
  ⟨84,85,17,.progression 11,9995128121,113807695⟩,
  ⟨85,86,17,.progression 10,9438684681,102344573⟩,
  ⟨86,87,17,.progression 10,4509902106,47046710⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87650403901 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7900453791,73674073⟩,
  ⟨90,91,16,.progression 8,3718871213,32940018⟩,
  ⟨91,92,16,.progression 8,3664437091,32048147⟩,
  ⟨92,93,16,.progression 8,6792117728,55763492⟩,
  ⟨93,94,16,.progression 7,3244440833,25628644⟩,
  ⟨94,95,16,.progression 7,3125271846,23922348⟩,
  ⟨95,96,16,.progression 7,5993875515,44313300⟩,
  ⟨96,97,16,.progression 7,5659824388,39926447⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10452661552,69058068⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2414911639,14958098⟩,
  ⟨129,130,16,.progression 5,6757556077,39495745⟩,
  ⟨130,131,16,.progression 5,6436310063,36129926⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66648590042 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2031820284,10913204⟩,
  ⟨132,133,16,.progression 5,3924360479,20506786⟩,
  ⟨133,134,16,.progression 5,5621814687,28348687⟩,
  ⟨134,135,16,.progression 4,3619721189,17740437⟩,
  ⟨135,136,16,.progression 4,1742065496,8272692⟩,
  ⟨136,137,16,.progression 4,6549596518,29601950⟩,
  ⟨137,138,16,.progression 4,1544202781,6667916⟩,
  ⟨138,139,16,.progression 4,4455018149,18676459⟩,
  ⟨139,140,16,.progression 3,4267083769,17302480⟩,
  ⟨140,141,16,.progression 3,4059005929,15800696⟩,
  ⟨141,142,16,.progression 3,3883321374,14592077⟩,
  ⟨142,143,16,.progression 3,3693094165,13345535⟩,
  ⟨143,144,16,.progression 3,4699773260,16395116⟩,
  ⟨144,145,16,.progression 2,5586174275,18717647⟩,
  ⟨145,146,15,.progression 2,3171737612,10158326⟩,
  ⟨146,147,15,.progression 2,3059698512,9522675⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62165051162 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2918229408,8751394⟩,
  ⟨148,149,15,.progression 1,2776274143,8001764⟩,
  ⟨149,150,15,.progression 1,4439536953,12390170⟩,
  ⟨150,151,15,.progression 1,5068877820,13624466⟩,
  ⟨151,152,15,.progression 1,4005777849,10357953⟩,
  ⟨152,153,15,.progression 1,3843087810,9650904⟩,
  ⟨153,154,15,.progression 0,2926664143,7079584⟩,
  ⟨154,155,15,.progression 0,4176300761,9708681⟩,
  ⟨155,156,15,.progression 0,2674727713,6026746⟩,
  ⟨156,157,15,.progression 0,4431830684,9582636⟩,
  ⟨157,158,15,.progression 0,3029212075,6342742⟩,
  ⟨158,159,15,.progression 0,3487637136,7091936⟩,
  ⟨159,160,15,.progression 0,3317639995,6521359⟩,
  ⟨160,161,15,.progression 21,3688626539,7019403⟩,
  ⟨161,162,15,.progression 21,4517597280,8267595⟩,
  ⟨162,163,15,.progression 21,3822094067,6729721⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59261261430 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2743064737,4670805⟩,
  ⟨192,193,15,.progression 21,3482372404,5719656⟩,
  ⟨193,194,15,.progression 21,3328000750,5293182⟩,
  ⟨194,195,15,.progression 21,3602772724,5580988⟩,
  ⟨195,196,15,.progression 21,2274759302,3401125⟩,
  ⟨196,197,15,.progression 21,5048571676,7318936⟩,
  ⟨197,198,14,.progression 21,3093081702,4362823⟩,
  ⟨198,199,14,.progression 21,4267560412,5877810⟩,
  ⟨199,200,14,.progression 21,3116696948,4187484⟩,
  ⟨200,201,14,.progression 21,2983805144,3933604⟩,
  ⟨201,202,14,.progression 21,3126774015,4044343⟩,
  ⟨202,256,14,.progression 20,2986350143,3749627⟩,
  ⟨256,257,14,.progression 20,3885959643,4739890⟩,
  ⟨257,258,14,.progression 20,2729249524,3245875⟩,
  ⟨258,260,14,.progression 20,3535978912,4089063⟩,
  ⟨260,261,14,.progression 20,3821919340,4314801⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54101447388 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2790250741,3082807⟩,
  ⟨262,264,14,.progression 20,2863418988,3099928⟩,
  ⟨264,265,14,.progression 20,4497543620,4787291⟩,
  ⟨265,266,14,.progression 20,2792703001,2924989⟩,
  ⟨266,267,14,.progression 20,3198786910,3307073⟩,
  ⟨267,269,14,.progression 20,2541849490,2599562⟩,
  ⟨269,270,14,.progression 20,3408967836,3459907⟩,
  ⟨270,271,14,.progression 20,3400267418,3429988⟩,
  ⟨271,273,14,.progression 20,3256626847,3274972⟩,
  ⟨273,274,14,.progression 19,3385353099,3339015⟩,
  ⟨274,275,14,.progression 19,3098267975,3005458⟩,
  ⟨275,277,14,.progression 19,3092692940,2958625⟩,
  ⟨277,278,14,.progression 19,3074329724,2905049⟩,
  ⟨278,279,14,.progression 19,3056477684,2860792⟩,
  ⟨279,281,14,.progression 19,3362984772,3124135⟩,
  ⟨281,282,14,.progression 19,2791772512,2581894⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50663035042 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3281217905,3027481⟩,
  ⟨283,284,14,.progression 19,3043233758,2808383⟩,
  ⟨284,286,14,.progression 19,3104926632,2872187⟩,
  ⟨286,287,14,.progression 19,3413958429,3174253⟩,
  ⟨287,288,13,.progression 19,2916306463,2734059⟩,
  ⟨288,290,13,.progression 19,3284318953,3110669⟩,
  ⟨290,291,13,.progression 19,2594132218,2487579⟩,
  ⟨291,320,13,.progression 19,3459486112,3366848⟩,
  ⟨320,322,13,.progression 19,2874959230,2847097⟩,
  ⟨322,323,12,.progression 19,2892816280,2918599⟩,
  ⟨323,325,12,.progression 19,3424617666,3531311⟩,
  ⟨325,326,11,.progression 19,3326995934,3520611⟩,
  ⟨326,327,11,.progression 19,3121137174,3390259⟩,
  ⟨327,328,11,.progression 19,2928410647,3269767⟩,
  ⟨328,330,11,.progression 19,2967211130,3410358⟩,
  ⟨330,331,10,.progression 19,2991355707,3549977⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49675103676 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2907281305,3567716⟩,
  ⟨332,334,10,.progression 19,3308844869,4199464⟩,
  ⟨334,335,10,.progression 19,3072954607,4039375⟩,
  ⟨335,336,10,.progression 19,2982353124,4065697⟩,
  ⟨336,340,9,.progression 19,2891278650,4095654⟩,
  ⟨340,341,9,.progression 19,3287385173,4838074⟩,
  ⟨341,345,9,.progression 19,3143147192,4813033⟩,
  ⟨345,349,9,.progression 19,2820310855,4499802⟩,
  ⟨349,352,8,.progression 19,3049744049,5066777⟩,
  ⟨352,384,8,.progression 19,3085079435,5343372⟩,
  ⟨384,389,8,.progression 19,2815133576,5099853⟩,
  ⟨389,394,8,.progression 19,3095277791,5844954⟩,
  ⟨394,398,8,.progression 19,3131393832,6186280⟩,
  ⟨398,402,8,.progression 19,3135571765,6472736⟩,
  ⟨402,407,7,.progression 19,3076876453,6646507⟩,
  ⟨407,411,7,.progression 19,2843229479,6418264⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48727059713 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3034731466,7176145⟩,
  ⟨418,452,7,.progression 19,2882136541,7126536⟩,
  ⟨452,458,7,.progression 19,3180652947,8239906⟩,
  ⟨458,463,7,.progression 19,2870715038,7789651⟩,
  ⟨463,470,7,.progression 18,2932522536,8320180⟩,
  ⟨470,475,7,.progression 18,3295189583,9774791⟩,
  ⟨475,482,6,.progression 18,2965167449,9196896⟩,
  ⟨482,516,6,.progression 18,3013546694,9787010⟩,
  ⟨516,522,6,.progression 18,2935899237,9973127⟩,
  ⟨522,528,6,.geometry,2957790406,9974733⟩,
  ⟨528,533,6,.geometry,3252556571,10387946⟩,
  ⟨533,540,6,.geometry,2857367208,8647796⟩,
  ⟨540,546,5,.geometry,2922102844,8388919⟩,
  ⟨546,581,5,.geometry,3055437996,8320145⟩,
  ⟨581,589,5,.geometry,3053878876,7887080⟩,
  ⟨589,596,5,.geometry,2983721321,7305321⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 48331712895 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3095421172,7184076⟩,
  ⟨604,611,5,.geometry,3045292141,6705035⟩,
  ⟨611,647,5,.geometry,2924188165,6096211⟩,
  ⟨647,654,5,.geometry,2980419135,5888986⟩,
  ⟨654,662,5,.geometry,2936936398,5500173⟩,
  ⟨662,674,5,.geometry,3123171354,5536810⟩,
  ⟨674,716,4,.geometry,3010321402,5050686⟩,
  ⟨716,728,4,.geometry,3083431438,4903557⟩,
  ⟨728,769,4,.geometry,3027912270,4566441⟩,
  ⟨769,782,4,.geometry,2986309527,4266309⟩,
  ⟨782,795,4,.geometry,3116006337,4218251⟩,
  ⟨795,837,4,.geometry,3021944139,3876856⟩,
  ⟨837,852,4,.geometry,3037170941,3689949⟩,
  ⟨852,866,4,.geometry,3045706800,3502148⟩,
  ⟨866,910,4,.geometry,3036567917,3304764⟩,
  ⟨910,924,4,.geometry,3030179452,3120618⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 48578389458 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3135089635,3054999⟩,
  ⟨968,981,3,.geometry,3076604085,2838750⟩,
  ⟨981,1024,3,.geometry,3120702540,2728251⟩,
  ⟨1024,1037,3,.geometry,3020486546,2503364⟩,
  ⟨1037,1051,3,.geometry,3174654951,2491228⟩,
  ⟨1051,1097,3,.geometry,3045832447,2263892⟩,
  ⟨1097,1155,3,.geometry,3030062876,2132817⟩,
  ⟨1155,1182,3,.geometry,3138320985,2089687⟩,
  ⟨1182,1238,3,.geometry,3115149945,1962921⟩,
  ⟨1238,1291,3,.geometry,3143533545,1874644⟩,
  ⟨1291,1345,2,.geometry,3095830503,1746473⟩,
  ⟨1345,1372,2,.geometry,3190674482,1706416⟩,
  ⟨1372,1377,2,.geometry,3120054070,1580769⟩,
  ⟨1377,1410,2,.geometry,3101712848,1490369⟩,
  ⟨1410,1415,2,.geometry,3178522365,1446044⟩,
  ⟨1415,1420,2,.geometry,3101621344,1337151⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49822100942 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3188013076,1301345⟩,
  ⟨1425,1429,1,.geometry,3117682494,1205441⟩,
  ⟨1429,1433,1,.geometry,3112442052,1139849⟩,
  ⟨1433,1439,1,.geometry,3216978109,1115682⟩,
  ⟨1439,1443,1,.geometry,3229593374,1060553⟩,
  ⟨1443,1476,1,.geometry,3191363581,991569⟩,
  ⟨1476,1480,1,.geometry,3185309656,936544⟩,
  ⟨1480,1485,1,.geometry,3154291149,877066⟩,
  ⟨1485,1490,1,.geometry,3183709051,837722⟩,
  ⟨1490,1495,1,.geometry,3251267022,808385⟩,
  ⟨1495,1499,1,.geometry,3258998747,765834⟩,
  ⟨1499,1539,1,.geometry,3204465718,711260⟩,
  ⟨1539,1544,0,.geometry,3274858057,688059⟩,
  ⟨1544,1549,0,.geometry,3278247947,652386⟩,
  ⟨1549,1554,0,.geometry,3278484899,617946⟩,
  ⟨1554,1600,0,.geometry,3255060747,580699⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 51395056019 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3309574238,558958⟩,
  ⟨1605,1610,0,.geometry,3282944052,524765⟩,
  ⟨1610,1615,0,.geometry,3287668973,496957⟩,
  ⟨1615,1666,0,.geometry,3323504245,475117⟩,
  ⟨1666,1671,0,.geometry,3345365175,452121⟩,
  ⟨1671,1676,0,.geometry,3324752565,424600⟩,
  ⟨1676,1729,0,.geometry,3380862141,407960⟩,
  ⟨1729,1734,0,.geometry,3374267418,384530⟩,
  ⟨1734,1739,0,.geometry,3401345079,365896⟩,
  ⟨1739,1795,0,.geometry,3407975128,345993⟩,
  ⟨1795,1800,0,.geometry,3421211454,327634⟩,
  ⟨1800,1856,21,.geometry,3433755310,311301⟩,
  ⟨1856,1861,21,.geometry,3417134428,293397⟩,
  ⟨1861,1920,21,.geometry,3477695187,282656⟩,
  ⟨1920,1925,21,.geometry,3500077630,269138⟩,
  ⟨1925,1985,21,.geometry,3443619353,250561⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 54137923960 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3500070441,240860⟩,
  ⟨1991,2051,21,.geometry,3487847011,226896⟩,
  ⟨2051,2052,21,.geometry,141432423,8927⟩,
  ⟨2052,2058,21,.off,3389496562,0⟩,
  ⟨2058,2122,21,.off,3561221761,0⟩,
  ⟨2122,2180,21,.off,3512754194,0⟩,
  ⟨2180,2184,21,.off,3578677970,0⟩,
  ⟨2184,2244,21,.off,3587815841,0⟩,
  ⟨2244,2306,21,.off,3604107303,0⟩,
  ⟨2306,2369,21,.off,3667559330,0⟩,
  ⟨2369,2433,21,.off,3660406235,0⟩,
  ⟨2433,2497,21,.off,3686118994,0⟩,
  ⟨2497,2561,21,.off,3713573843,0⟩,
  ⟨2561,2625,21,.off,3734804439,0⟩,
  ⟨2625,2689,21,.off,3787708933,0⟩,
  ⟨2689,2754,21,.off,3825635335,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 54439707298 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3862802072,0⟩,
  ⟨2819,2884,21,.off,3906291140,0⟩,
  ⟨2884,3009,21,.off,3918307111,0⟩,
  ⟨3009,3076,21,.off,3981823611,0⟩,
  ⟨3076,3203,21,.off,4054055316,0⟩,
  ⟨3203,3328,21,.off,4085468173,0⟩,
  ⟨3328,3396,20,.off,4101373620,0⟩,
  ⟨3396,3530,20,.off,4153455984,0⟩,
  ⟨3530,3531,20,.off,4157710604,0⟩,
  ⟨3531,3532,20,.off,4220642861,0⟩,
  ⟨3532,3534,20,.off,4220448199,0⟩,
  ⟨3534,3535,20,.off,4282527612,0⟩,
  ⟨3535,3536,20,.off,4307275402,0⟩,
  ⟨3536,3538,20,.off,4366754822,0⟩,
  ⟨3538,3539,20,.off,4398107880,0⟩,
  ⟨3539,3540,20,.off,4169762507,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5632742 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5632742 66186806914 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 128813641204 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66648590042) (y := 62165051162) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216464045105 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87650403901) (y := 128813641204) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113362708818 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59261261430) (y := 54101447388) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 100338138718 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 50663035042) (y := 49675103676) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 213700847536 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113362708818) (y := 100338138718) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 430164892641 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216464045105) (y := 213700847536) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 97058772608 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 48727059713) (y := 48331712895) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 98400490400 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 48578389458) (y := 49822100942) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 195459263008 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 97058772608) (y := 98400490400) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1244660 (atoms : Atoms) : Ideal.Paid params 261220 1244660 105532979979 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1244660)
    (x := 51395056019) (y := 54137923960) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1244660_5632742 (atoms : Atoms) : Ideal.Paid params 1244660 5632742 120626514212 [] :=
  Ideal.Paid.append (o := params) (a := 1244660) (b := 2587549) (c := 5632742)
    (x := 54439707298) (y := 66186806914) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_5632742 (atoms : Atoms) : Ideal.Paid params 261220 5632742 226159494191 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1244660) (c := 5632742)
    (x := 105532979979) (y := 120626514212) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1244660 atoms) (M1244660_5632742 atoms)

private theorem M11515_5632742 (atoms : Atoms) : Ideal.Paid params 11515 5632742 421618757199 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 5632742)
    (x := 195459263008) (y := 226159494191) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_5632742 atoms)

private theorem M59_5632742 (atoms : Atoms) : Ideal.Paid params 59 5632742 851783649840 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 5632742)
    (x := 430164892641) (y := 421618757199) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_5632742 atoms)

private theorem budget : ticks 147516764828 ≤ params.sharpMainLo - ticks 851783649840 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 147516764828 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 851783649840) (amount := 147516764828)
    valid logRange (M59_5632742 atoms) budget

end Ideal.G656
