import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G670 and Blocks.VerifiedGroups.V670. -/
namespace Ideal.G670

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3290517890179379200,3330004104861531750,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,301444902183983266,100583627727710275,7856166568134125104500189⟩,
  ⟨1,5,584008887975865150,159323410324601446,7297762571869689741680323⟩,
  ⟨2,5,751672927997044326,180179333134284154,7162975400357584654103114⟩,
  ⟨2,6,1369772701271700004,283089452251365680,6740562032493755317142396⟩,
  ⟨2,7,2209106579840486578,415352962727961080,6401187189936490721635494⟩,
  ⟨2,8,3306638022306891870,579422355487101945,6149774105411476524190343⟩,
  ⟨2,9,4699697550987686448,777093123883448099,5969114908344173334567783⟩,
  ⟨2,10,6364023792910943714,1006665474208143641,5812878071458319056105722⟩,
  ⟨2,11,8348916689345138420,1270386712429349023,5692308362494781330309519⟩,
  ⟨2,12,10646786267819790478,1567636133701511537,5591016365758603006784573⟩,
  ⟨2,13,13246600417168625736,1897876135932729525,5500737004293580857448884⟩,
  ⟨2,14,16174194720596981441,2262018924841760546,5423689941090862966831804⟩,
  ⟨3,13,22163162854521842189,2766532646779240676,5316884007295536005426624⟩,
  ⟨3,14,27312688996280737109,3335559174282944221,5221283593767159663137160⟩,
  ⟨3,15,33103626667780830454,3962202011475237522,5140336442668147294970546⟩,
  ⟨4,15,59377430713034816301,6179686004969619964,5068122547616713402880288⟩,
  ⟨5,15,105491638715751842831,9646963114230939296,5032922795949955796456011⟩,
  ⟨6,15,186176980720662894353,15057105153098720662,5016754314414309855835261⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8674227839,156728104⟩,
  ⟨35,66,17,.progression 14,8388286420,147102818⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7627742539,122940970⟩,
  ⟨70,72,17,.progression 14,7191736397,110091527⟩,
  ⟨72,75,17,.progression 14,6994048058,104542252⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6457907172,90211538⟩,
  ⟨79,80,17,.progression 14,6145026976,82385249⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5726159283,72375312⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 12,5251222134,61831901⟩,
  ⟨84,85,17,.progression 11,9988061942,112783070⟩,
  ⟨85,86,17,.progression 11,9431594054,101417314⟩,
  ⟨86,87,17,.progression 10,4506347047,46615895⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87591385811 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7893286630,72958848⟩,
  ⟨90,91,17,.progression 9,3715577715,32629150⟩,
  ⟨91,92,17,.progression 9,3661324996,31753596⟩,
  ⟨92,93,17,.progression 8,6787681387,55180865⟩,
  ⟨93,94,16,.progression 8,3242308917,25371741⟩,
  ⟨94,95,16,.progression 7,3123134775,23692647⟩,
  ⟨95,96,16,.progression 7,5989589820,43851519⟩,
  ⟨96,97,16,.progression 7,5655523119,39461444⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 7,10444015134,68322603⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2412739209,14778103⟩,
  ⟨129,130,16,.progression 6,6751010357,39093344⟩,
  ⟨130,131,16,.progression 5,6429744406,35729739⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66588760064 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2029624311,10778924⟩,
  ⟨132,133,16,.progression 5,3919958921,20237085⟩,
  ⟨133,134,16,.progression 5,5615193451,27941885⟩,
  ⟨134,135,16,.progression 5,3615297488,17503642⟩,
  ⟨135,136,16,.progression 4,1739848419,8176869⟩,
  ⟨136,137,16,.progression 4,6540694348,29215756⟩,
  ⟨137,138,16,.progression 4,1541969245,6570683⟩,
  ⟨138,139,16,.progression 4,4448301460,18383387⟩,
  ⟨139,140,16,.progression 4,4260349358,17035174⟩,
  ⟨140,141,16,.progression 3,4052250997,15604364⟩,
  ⟨141,142,16,.progression 3,3876548242,14394684⟩,
  ⟨142,143,16,.progression 3,3686300402,13146938⟩,
  ⟨143,144,16,.progression 3,4690689333,16128827⟩,
  ⟨144,145,16,.progression 3,5574784855,18447527⟩,
  ⟨145,146,16,.progression 2,3166144144,10034597⟩,
  ⟨146,147,16,.progression 2,3054912613,9398397⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62065866326 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 2,2914156204,8627540⟩,
  ⟨148,149,15,.progression 2,2772187871,7891820⟩,
  ⟨149,150,15,.progression 1,4432708406,12209495⟩,
  ⟨150,151,15,.progression 1,5060657491,13406318⟩,
  ⟨151,152,15,.progression 1,3998904391,10174971⟩,
  ⟨152,153,15,.progression 1,3836196200,9466990⟩,
  ⟨153,154,15,.progression 1,2921133605,6960082⟩,
  ⟨154,155,15,.progression 0,4167978732,9573250⟩,
  ⟨155,156,15,.progression 0,2669165626,5936002⟩,
  ⟨156,157,15,.progression 0,4422063505,9422746⟩,
  ⟨157,158,15,.progression 0,3022216179,6227907⟩,
  ⟨158,159,15,.progression 0,3479220232,6953427⟩,
  ⟨159,160,15,.progression 0,3309196737,6381995⟩,
  ⟨160,161,15,.progression 0,3678746402,6864511⟩,
  ⟨161,162,15,.progression 0,4504855737,8142659⟩,
  ⟨162,163,15,.progression 21,3810733399,6624006⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59134984436 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2734520904,4591072⟩,
  ⟨192,193,15,.progression 21,3470945946,5612680⟩,
  ⟨193,194,15,.progression 21,3316542178,5185590⟩,
  ⟨194,195,15,.progression 21,3589851173,5459360⟩,
  ⟨195,196,15,.progression 21,2266115979,3319484⟩,
  ⟨196,197,15,.progression 21,5028341605,7127245⟩,
  ⟨197,198,15,.progression 21,3081049679,4238858⟩,
  ⟨198,199,15,.progression 21,4253099670,5697746⟩,
  ⟨199,200,15,.progression 21,3107998277,4048098⟩,
  ⟨200,201,14,.progression 21,2975121129,3793482⟩,
  ⟨201,202,14,.progression 21,3117191454,3889306⟩,
  ⟨202,256,14,.progression 21,2976738979,3645833⟩,
  ⟨256,257,14,.progression 20,3872813717,4618829⟩,
  ⟨257,258,14,.progression 20,2719582228,3156613⟩,
  ⟨258,260,14,.progression 20,3522752615,3966558⟩,
  ⟨260,261,14,.progression 20,3806883677,4175138⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53912075102 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2778718526,2975389⟩,
  ⟨262,264,14,.progression 20,2850961132,2983554⟩,
  ⟨264,265,14,.progression 20,4477018031,4595044⟩,
  ⟨265,266,14,.progression 20,2779274551,2798852⟩,
  ⟨266,267,14,.progression 20,3182624626,3154843⟩,
  ⟨267,269,14,.progression 20,2528339855,2471966⟩,
  ⟨269,270,14,.progression 20,3390002280,3280337⟩,
  ⟨270,271,14,.progression 20,3380336299,3240745⟩,
  ⟨271,273,14,.progression 20,3236640657,3084739⟩,
  ⟨273,274,14,.progression 20,3363482660,3192785⟩,
  ⟨274,275,14,.progression 19,3077247026,2877447⟩,
  ⟨275,277,14,.progression 19,3070695768,2824303⟩,
  ⟨277,278,14,.progression 19,3051347388,2764308⟩,
  ⟨278,279,14,.progression 19,3032507107,2713595⟩,
  ⟨279,281,14,.progression 19,3335242182,2953283⟩,
  ⟨281,282,14,.progression 19,2767662552,2433026⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50350444856 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3251456303,2843207⟩,
  ⟨283,284,14,.progression 19,3014321531,2628901⟩,
  ⟨284,286,14,.progression 19,3074065038,2680118⟩,
  ⟨286,287,14,.progression 19,3378315043,2951814⟩,
  ⟨287,288,14,.progression 19,2886247911,2533908⟩,
  ⟨288,290,14,.progression 19,3251271779,2873945⟩,
  ⟨290,291,13,.progression 19,2568106008,2291247⟩,
  ⟨291,320,13,.progression 19,3423103771,3091702⟩,
  ⟨320,322,13,.progression 19,2843229945,2606523⟩,
  ⟨322,323,13,.progression 19,2860647626,2664703⟩,
  ⟨323,325,13,.progression 19,3387673907,3215288⟩,
  ⟨325,326,12,.progression 19,3294986144,3196707⟩,
  ⟨326,327,12,.progression 19,3092609915,3070812⟩,
  ⟨327,328,11,.progression 19,2902244592,2954852⟩,
  ⟨328,330,11,.progression 19,2939424969,3075220⟩,
  ⟨330,331,11,.progression 19,2963888899,3194365⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49177466693 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2881283114,3203975⟩,
  ⟨332,334,10,.progression 19,3279098741,3764560⟩,
  ⟨334,335,10,.progression 19,3043985353,3614941⟩,
  ⟨335,336,10,.progression 19,2952864134,3632741⟩,
  ⟨336,340,10,.progression 19,2863085680,3654090⟩,
  ⟨340,341,10,.progression 19,3256336128,4310735⟩,
  ⟨341,345,9,.progression 19,3113849514,4283064⟩,
  ⟨345,349,9,.progression 19,2792716689,3999635⟩,
  ⟨349,352,9,.progression 19,3019374750,4498918⟩,
  ⟨352,384,9,.progression 19,3055519685,4739979⟩,
  ⟨384,389,9,.progression 19,2789341829,4519738⟩,
  ⟨389,394,8,.progression 19,3065992603,5176038⟩,
  ⟨394,398,8,.progression 19,3100274091,5474079⟩,
  ⟨398,402,8,.progression 19,3102901936,5723669⟩,
  ⟨402,407,8,.progression 19,3044608612,5873630⟩,
  ⟨407,411,8,.progression 19,2814787998,5668824⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48248159473 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,8,.progression 19,3005984717,6334892⟩,
  ⟨418,452,7,.progression 19,2853802747,6288224⟩,
  ⟨452,458,7,.progression 19,3147844520,7267480⟩,
  ⟨458,463,7,.progression 19,2839663315,6867683⟩,
  ⟨463,470,7,.progression 19,2899288805,7341197⟩,
  ⟨470,475,7,.progression 18,3256029740,8638429⟩,
  ⟨475,482,7,.progression 18,2929741492,8123098⟩,
  ⟨482,516,7,.progression 18,2979644740,8639793⟩,
  ⟨516,522,7,.progression 18,2904952067,8800017⟩,
  ⟨522,528,6,.progression 18,2925555710,9272690⟩,
  ⟨528,533,6,.geometry,3215376196,10448601⟩,
  ⟨533,540,6,.geometry,2823140450,8698291⟩,
  ⟨540,546,6,.geometry,2887322758,8437902⟩,
  ⟨546,581,6,.geometry,3021668520,8368727⟩,
  ⟨581,589,6,.geometry,3022832006,7933133⟩,
  ⟨589,596,5,.geometry,2952165765,7347978⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47793821683 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3061101898,7226025⟩,
  ⟨604,611,5,.geometry,3009936538,6744186⟩,
  ⟨611,647,5,.geometry,2888593403,6131807⟩,
  ⟨647,654,5,.geometry,2942431454,5923372⟩,
  ⟨654,662,5,.geometry,2897759028,5532289⟩,
  ⟨662,674,5,.geometry,3079544311,5569140⟩,
  ⟨674,716,5,.geometry,2966459950,5080178⟩,
  ⟨716,728,5,.geometry,3042191103,4932189⟩,
  ⟨728,769,5,.geometry,2991139618,4593105⟩,
  ⟨769,782,4,.geometry,2951071500,4291220⟩,
  ⟨782,795,4,.geometry,3077487679,4242882⟩,
  ⟨795,837,4,.geometry,2982831225,3899493⟩,
  ⟨837,852,4,.geometry,2996007209,3711494⟩,
  ⟨852,866,4,.geometry,3002480241,3522597⟩,
  ⟨866,910,4,.geometry,2991462819,3324061⟩,
  ⟨910,924,4,.geometry,2983088160,3138840⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 47941449014 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3084140483,3072838⟩,
  ⟨968,981,4,.geometry,3029052103,2855326⟩,
  ⟨981,1024,4,.geometry,3077677888,2744182⟩,
  ⟨1024,1037,3,.geometry,2983102445,2517981⟩,
  ⟨1037,1051,3,.geometry,3133483502,2505774⟩,
  ⟨1051,1097,3,.geometry,3004475580,2277111⟩,
  ⟨1097,1155,3,.geometry,2987001338,2145271⟩,
  ⟨1155,1182,3,.geometry,3091622815,2101889⟩,
  ⟨1182,1238,3,.geometry,3066656404,1974383⟩,
  ⟨1238,1291,3,.geometry,3092370022,1885590⟩,
  ⟨1291,1345,3,.geometry,3044522841,1756670⟩,
  ⟨1345,1372,3,.geometry,3144295589,1716380⟩,
  ⟨1372,1377,3,.geometry,3081394811,1589999⟩,
  ⟨1377,1410,2,.geometry,3064528384,1499071⟩,
  ⟨1410,1415,2,.geometry,3138580538,1454488⟩,
  ⟨1415,1420,2,.geometry,3060816487,1344959⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49117163142 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3144093706,1308943⟩,
  ⟨1425,1429,2,.geometry,3073680090,1212479⟩,
  ⟨1429,1433,2,.geometry,3069127701,1146505⟩,
  ⟨1433,1439,2,.geometry,3172867821,1122197⟩,
  ⟨1439,1443,1,.geometry,3183723680,1066746⟩,
  ⟨1443,1476,1,.geometry,3143908226,997358⟩,
  ⟨1476,1480,1,.geometry,3135752872,942012⟩,
  ⟨1480,1485,1,.geometry,3102948116,882187⟩,
  ⟨1485,1490,1,.geometry,3129550173,842614⟩,
  ⟨1490,1495,1,.geometry,3193430892,813105⟩,
  ⟨1495,1499,1,.geometry,3198421365,770305⟩,
  ⟨1499,1539,1,.geometry,3142236507,715413⟩,
  ⟨1539,1544,1,.geometry,3214521558,692077⟩,
  ⟨1544,1549,1,.geometry,3226013142,656195⟩,
  ⟨1549,1554,0,.geometry,3234209005,621554⟩,
  ⟨1554,1600,0,.geometry,3209023287,584089⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50587881920 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3260587943,562222⟩,
  ⟨1605,1610,0,.geometry,3232106209,527829⟩,
  ⟨1610,1615,0,.geometry,3234397770,499859⟩,
  ⟨1615,1666,0,.geometry,3267192551,477892⟩,
  ⟨1666,1671,0,.geometry,3286110380,454761⟩,
  ⟨1671,1676,0,.geometry,3263205067,427079⟩,
  ⟨1676,1729,0,.geometry,3315487218,410342⟩,
  ⟨1729,1734,0,.geometry,3306130968,386775⟩,
  ⟨1734,1739,0,.geometry,3329642441,368032⟩,
  ⟨1739,1795,0,.geometry,3333013127,348013⟩,
  ⟨1795,1800,0,.geometry,3342714978,329547⟩,
  ⟨1800,1856,0,.geometry,3365551409,313118⟩,
  ⟨1856,1861,0,.geometry,3360918380,295110⟩,
  ⟨1861,1920,21,.geometry,3426559044,284306⟩,
  ⟨1920,1925,21,.geometry,3446211043,270710⟩,
  ⟨1925,1985,21,.geometry,3388186315,252024⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 53164222462 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3441149691,242266⟩,
  ⟨1991,2051,21,.geometry,3426456908,228221⟩,
  ⟨2051,2058,21,.geometry,3466116131,218368⟩,
  ⟨2058,2118,21,.geometry,2550717759,153021⟩,
  ⟨2118,2122,21,.off,941356467,0⟩,
  ⟨2122,2180,21,.off,3442247898,0⟩,
  ⟨2180,2184,21,.off,3503687835,0⟩,
  ⟨2184,2244,21,.off,3509357536,0⟩,
  ⟨2244,2306,21,.off,3521890319,0⟩,
  ⟨2306,2369,21,.off,3580325578,0⟩,
  ⟨2369,2433,21,.off,3569654428,0⟩,
  ⟨2433,2497,21,.off,3590914283,0⟩,
  ⟨2497,2561,21,.off,3613699507,0⟩,
  ⟨2561,2625,21,.off,3630262516,0⟩,
  ⟨2625,2689,21,.off,3677396075,0⟩,
  ⟨2689,2754,21,.off,3709768969,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 53175843776 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3741214011,0⟩,
  ⟨2819,2884,21,.off,3778559677,0⟩,
  ⟨2884,3009,21,.off,3785293541,0⟩,
  ⟨3009,3076,21,.off,3841567119,0⟩,
  ⟨3076,3203,21,.off,3905969513,0⟩,
  ⟨3203,3328,21,.off,3930776233,0⟩,
  ⟨3328,3396,21,.off,3958220110,0⟩,
  ⟨3396,3530,21,.off,4031738759,0⟩,
  ⟨3530,3531,20,.off,4056896685,0⟩,
  ⟨3531,3532,20,.off,4113994216,0⟩,
  ⟨3532,3534,20,.off,4109354845,0⟩,
  ⟨3534,3535,20,.off,4165173479,0⟩,
  ⟨3535,3536,20,.off,4184437722,0⟩,
  ⟨3536,3538,20,.off,4237229003,0⟩,
  ⟨3538,3539,20,.off,4262468957,0⟩,
  ⟨3539,3541,20,.off,4277034009,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 64379927879 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4343815079,0⟩,
  ⟨3542,3543,20,.off,4366534603,0⟩,
  ⟨3543,3544,20,.off,1284540902,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 9994890584 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154180145875 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87591385811) (y := 66588760064) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121200850762 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62065866326) (y := 59134984436) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275380996637 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154180145875) (y := 121200850762) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104262519958 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53912075102) (y := 50350444856) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 97425626166 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 49177466693) (y := 48248159473) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 201688146124 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104262519958) (y := 97425626166) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 477069142761 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275380996637) (y := 201688146124) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95735270697 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47793821683) (y := 47941449014) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 99705045062 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 49117163142) (y := 50587881920) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 195440315759 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95735270697) (y := 99705045062) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 106340066238 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 53164222462) (y := 53175843776) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 74374818463 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 64379927879) (y := 9994890584) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 180714884701 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 106340066238) (y := 74374818463) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 376155200460 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 195440315759) (y := 180714884701) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 853224343221 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 477069142761) (y := 376155200460) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 146161162237 ≤ params.sharpMainLo - ticks 853224343221 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 146161162237 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 853224343221) (amount := 146161162237)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G670
