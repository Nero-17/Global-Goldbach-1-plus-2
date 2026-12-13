import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G669 and Blocks.VerifiedGroups.V669. -/
namespace Ideal.G669

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3251499891481600000,3290517890179379200,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,303248178090304892,101185329807174533,7856166568190797030683713⟩,
  ⟨1,5,587502492103682952,160276500101390632,7297762571922333516247861⟩,
  ⟨2,5,756169516464713780,181257185284505561,7162975400409256116211621⟩,
  ⟨2,6,1377966829194819813,284782923802771237,6740562032542379621455189⟩,
  ⟨2,7,2222321693493379941,417837648824803891,6401187189982666882078228⟩,
  ⟨2,8,3326418687363563777,582888522338117396,6149774105455839069348293⟩,
  ⟨2,9,4727811648336768374,781741778531735672,5969114908387232660834969⟩,
  ⟨2,10,6402094069308938146,1012687455348013017,5812878071500251338742869⟩,
  ⟨2,11,8398860809116000921,1277986302381123205,5692308362535843860811565⟩,
  ⟨2,12,10710476491268004532,1577013901662366750,5591016365798934848532475⟩,
  ⟨2,13,13325843009335140682,1909229435106305779,5500737004333261452145891⟩,
  ⟨2,14,16270950497775042006,2275550565344420877,5423689941129987768135097⟩,
  ⟨3,13,22295745283921571339,2783082342630131436,5316884007333890342160013⟩,
  ⟨3,14,27476076446472435958,3355512848023717543,5221283593804824368415869⟩,
  ⟨3,15,33301656131799122638,3985904330067444349,5140336442705228072842413⟩,
  ⟨4,15,59732632903682827880,6216653551315157213,5068122547653273252320421⟩,
  ⟨5,15,106122701066235018878,9704672285171376716,5032922795986261725907197⟩,
  ⟨6,15,187290711477233779279,15147178375610216393,5016754314450499150922328⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8674375306,156767070⟩,
  ⟨35,66,17,.progression 14,8388434214,147141948⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7627891220,122980557⟩,
  ⟨70,72,17,.progression 14,7191885618,110131393⟩,
  ⟨72,75,17,.progression 14,6994197548,104582254⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6458057404,90251923⟩,
  ⟨79,80,17,.progression 14,6145177672,82425873⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5726310643,72409465⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 12,5251374297,61860225⟩,
  ⟨84,85,17,.progression 11,9988367205,112827334⟩,
  ⟨85,86,17,.progression 11,9431900374,101461892⟩,
  ⟨86,87,17,.progression 10,4506500627,46634506⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87593946568 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7893596255,72989746⟩,
  ⟨90,91,17,.progression 9,3715733082,32644713⟩,
  ⟨91,92,17,.progression 9,3661480505,31769188⟩,
  ⟨92,93,17,.progression 8,6787993798,55206035⟩,
  ⟨93,94,16,.progression 8,3242401017,25384396⟩,
  ⟨94,95,16,.progression 7,3123227098,23702570⟩,
  ⟨95,96,16,.progression 7,5989774964,43871468⟩,
  ⟨96,97,16,.progression 7,5655708936,39481532⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 7,10444388664,68363170⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2412833059,14785879⟩,
  ⟨129,130,16,.progression 5,6751293136,39115118⟩,
  ⟨130,131,16,.progression 5,6430028047,35747028⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66591519404 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2029719178,10784725⟩,
  ⟨132,133,16,.progression 5,3920149071,20248736⟩,
  ⟨133,134,16,.progression 5,5615479492,27959459⟩,
  ⟨134,135,16,.progression 5,3615488595,17515407⟩,
  ⟨135,136,16,.progression 4,1739944198,8181008⟩,
  ⟨136,137,16,.progression 4,6541078927,29232439⟩,
  ⟨137,138,16,.progression 4,1542065735,6574884⟩,
  ⟨138,139,16,.progression 4,4448591625,18396048⟩,
  ⟨139,140,16,.progression 4,4260640289,17047901⟩,
  ⟨140,141,16,.progression 3,4052542814,15612846⟩,
  ⟨141,142,16,.progression 3,3876840846,14403211⟩,
  ⟨142,143,16,.progression 3,3686593896,13155517⟩,
  ⟨143,144,16,.progression 3,4691081764,16140331⟩,
  ⟨144,145,16,.progression 3,5575276885,18461994⟩,
  ⟨145,146,16,.progression 2,3166440334,10039942⟩,
  ⟨146,147,16,.progression 2,3055209441,9403766⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62070301304 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 2,2914332169,8632940⟩,
  ⟨148,149,15,.progression 2,2772364401,7897252⟩,
  ⟨149,150,15,.progression 1,4433003403,12217300⟩,
  ⟨150,151,15,.progression 1,5061012614,13415742⟩,
  ⟨151,152,15,.progression 1,3999201329,10182876⟩,
  ⟨152,153,15,.progression 1,3836493922,9474935⟩,
  ⟨153,154,15,.progression 1,2921372527,6966477⟩,
  ⟨154,155,15,.progression 0,4168338249,9579101⟩,
  ⟨155,156,15,.progression 0,2669405911,5939922⟩,
  ⟨156,157,15,.progression 0,4422485453,9429654⟩,
  ⟨157,158,15,.progression 0,3022518406,6232868⟩,
  ⟨158,159,15,.progression 0,3479583847,6959410⟩,
  ⟨159,160,15,.progression 0,3309561491,6388015⟩,
  ⟨160,161,15,.progression 0,3679173230,6871576⟩,
  ⟨161,162,15,.progression 0,4505406179,8151797⟩,
  ⟨162,163,15,.progression 21,3811224187,6628573⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59140445756 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2734890003,4594517⟩,
  ⟨192,193,15,.progression 21,3471439576,5617301⟩,
  ⟨193,194,15,.progression 21,3317037195,5190238⟩,
  ⟨194,195,15,.progression 21,3590409392,5464615⟩,
  ⟨195,196,15,.progression 21,2266489376,3323011⟩,
  ⟨196,197,15,.progression 21,5029215557,7135526⟩,
  ⟨197,198,15,.progression 21,3081613159,4244213⟩,
  ⟨198,199,15,.progression 21,4253915848,5705525⟩,
  ⟨199,200,14,.progression 21,3108411629,4054119⟩,
  ⟨200,201,14,.progression 21,2975496284,3799535⟩,
  ⟨201,202,14,.progression 21,3117605426,3896004⟩,
  ⟨202,256,14,.progression 21,2977154187,3652568⟩,
  ⟨256,257,14,.progression 20,3873381629,4624059⟩,
  ⟨257,258,14,.progression 20,2719999861,3160469⟩,
  ⟨258,260,14,.progression 20,3523323999,3971850⟩,
  ⟨260,261,14,.progression 20,3807533227,4181172⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53920531070 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2779216725,2980029⟩,
  ⟨262,264,14,.progression 20,2851499319,2988581⟩,
  ⟨264,265,14,.progression 20,4477904749,4603349⟩,
  ⟨265,266,14,.progression 20,2779854668,2804301⟩,
  ⟨266,267,14,.progression 20,3183322847,3161420⟩,
  ⟨267,269,14,.progression 20,2528923479,2477478⟩,
  ⟨269,270,14,.progression 20,3390821604,3288095⟩,
  ⟨270,271,14,.progression 20,3381197335,3248921⟩,
  ⟨271,273,14,.progression 20,3237504073,3092957⟩,
  ⟨273,274,14,.progression 20,3364427476,3201803⟩,
  ⟨274,275,14,.progression 19,3078155144,2882977⟩,
  ⟨275,277,14,.progression 19,3071646059,2830106⟩,
  ⟨277,278,14,.progression 19,3052340238,2770388⟩,
  ⟨278,279,14,.progression 19,3033542650,2719954⟩,
  ⟨279,281,14,.progression 19,3336440678,2960664⟩,
  ⟨281,282,14,.progression 19,2768704117,2439457⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50363951641 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3252742022,2851168⟩,
  ⟨283,284,14,.progression 19,3015570556,2636654⟩,
  ⟨284,286,14,.progression 19,3075398277,2688416⟩,
  ⟨286,287,14,.progression 19,3379854858,2961424⟩,
  ⟨287,288,14,.progression 19,2887629703,2542555⟩,
  ⟨288,290,14,.progression 19,3252901930,2884171⟩,
  ⟨290,291,13,.progression 19,2569230356,2299729⟩,
  ⟨291,320,13,.progression 19,3424675510,3103589⟩,
  ⟨320,322,13,.progression 19,2844600669,2616916⟩,
  ⟨322,323,13,.progression 19,2862090809,2675672⟩,
  ⟨323,325,13,.progression 19,3389465788,3228941⟩,
  ⟨325,326,12,.progression 19,3296489921,3210700⟩,
  ⟨326,327,12,.progression 19,3094089481,3084613⟩,
  ⟨327,328,11,.progression 19,2903374982,2968457⟩,
  ⟨328,330,11,.progression 19,2940625348,3089698⟩,
  ⟨330,331,11,.progression 19,2965159782,3209727⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49199952422 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2882580182,3219689⟩,
  ⟨332,334,10,.progression 19,3280383792,3783348⟩,
  ⟨334,335,10,.progression 19,3045236842,3633277⟩,
  ⟨335,336,10,.progression 19,2954138076,3651445⟩,
  ⟨336,340,10,.progression 19,2864382224,3673166⟩,
  ⟨340,341,10,.progression 19,3257881404,4333517⟩,
  ⟨341,345,9,.progression 19,3115115192,4305959⟩,
  ⟨345,349,9,.progression 19,2793908774,4021243⟩,
  ⟨349,352,9,.progression 19,3020725549,4523450⟩,
  ⟨352,384,9,.progression 19,3056952249,4766046⟩,
  ⟨384,389,9,.progression 19,2790716321,4544799⟩,
  ⟨389,394,8,.progression 19,3067257741,5204935⟩,
  ⟨394,398,8,.progression 19,3101618483,5504847⟩,
  ⟨398,402,8,.progression 19,3104313292,5756029⟩,
  ⟨402,407,8,.progression 19,3046062099,5907019⟩,
  ⟨407,411,8,.progression 19,2816194909,5701201⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48269997099 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3007479835,6371234⟩,
  ⟨418,452,7,.progression 19,2855026784,6324439⟩,
  ⟨452,458,7,.progression 19,3149261864,7309489⟩,
  ⟨458,463,7,.progression 19,2841004768,6907513⟩,
  ⟨463,470,7,.progression 19,2900724522,7383898⟩,
  ⟨470,475,7,.progression 18,3257721469,8687521⟩,
  ⟨475,482,7,.progression 18,2931337170,8169487⟩,
  ⟨482,516,7,.progression 18,2981346404,8689354⟩,
  ⟨516,522,6,.progression 18,2906684352,8850696⟩,
  ⟨522,528,6,.progression 18,2926948268,9326284⟩,
  ⟨528,533,6,.geometry,3216982410,10445679⟩,
  ⟨533,540,6,.geometry,2824619066,8695858⟩,
  ⟨540,546,6,.geometry,2888907100,8435542⟩,
  ⟨546,581,6,.geometry,3023406193,8366386⟩,
  ⟨581,589,5,.geometry,3024410746,7930915⟩,
  ⟨589,596,5,.geometry,2953528984,7345922⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47818630152 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3062584511,7224004⟩,
  ⟨604,611,5,.geometry,3011463922,6742300⟩,
  ⟨611,647,5,.geometry,2890131118,6130092⟩,
  ⟨647,654,5,.geometry,2944072545,5921715⟩,
  ⟨654,662,5,.geometry,2899451514,5530742⟩,
  ⟨662,674,5,.geometry,3081429025,5567583⟩,
  ⟨674,716,5,.geometry,2968361879,5078757⟩,
  ⟨716,728,5,.geometry,3044233949,4930810⟩,
  ⟨728,769,5,.geometry,2993241423,4591820⟩,
  ⟨769,782,4,.geometry,2952593803,4290020⟩,
  ⟨782,795,4,.geometry,3079151708,4241695⟩,
  ⟨795,837,4,.geometry,2984520926,3898402⟩,
  ⟨837,852,4,.geometry,2997785507,3710456⟩,
  ⟨852,866,4,.geometry,3004347655,3521612⟩,
  ⟨866,910,4,.geometry,2993411386,3323131⟩,
  ⟨910,924,4,.geometry,2985122532,3137962⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 47969744504 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3086341517,3071978⟩,
  ⟨968,981,4,.geometry,3031314660,2854527⟩,
  ⟨981,1024,4,.geometry,3080083163,2743414⟩,
  ⟨1024,1037,3,.geometry,2984717461,2517277⟩,
  ⟨1037,1051,3,.geometry,3135262133,2505073⟩,
  ⟨1051,1097,3,.geometry,3006262222,2276474⟩,
  ⟨1097,1155,3,.geometry,2988861623,2144671⟩,
  ⟨1155,1182,3,.geometry,3093640204,2101301⟩,
  ⟨1182,1238,3,.geometry,3068751354,1973831⟩,
  ⟨1238,1291,3,.geometry,3094580317,1885063⟩,
  ⟨1291,1345,3,.geometry,3046800108,1756179⟩,
  ⟨1345,1372,3,.geometry,3146755948,1715900⟩,
  ⟨1372,1377,3,.geometry,3083917422,1589554⟩,
  ⟨1377,1410,2,.geometry,3066134775,1498652⟩,
  ⟨1410,1415,2,.geometry,3140306049,1454081⟩,
  ⟨1415,1420,2,.geometry,3062579281,1344583⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49149740795 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3145991049,1308577⟩,
  ⟨1425,1429,2,.geometry,3075622607,1212140⟩,
  ⟨1429,1433,2,.geometry,3071159028,1146184⟩,
  ⟨1433,1439,2,.geometry,3175066375,1121883⟩,
  ⟨1439,1443,1,.geometry,3185705278,1066447⟩,
  ⟨1443,1476,1,.geometry,3145958325,997079⟩,
  ⟨1476,1480,1,.geometry,3137893754,941749⟩,
  ⟨1480,1485,1,.geometry,3105166166,881940⟩,
  ⟨1485,1490,1,.geometry,3131889869,842378⟩,
  ⟨1490,1495,1,.geometry,3195929447,812878⟩,
  ⟨1495,1499,1,.geometry,3201038344,770090⟩,
  ⟨1499,1539,1,.geometry,3144924846,715213⟩,
  ⟨1539,1544,1,.geometry,3217394878,691883⟩,
  ⟨1544,1549,1,.geometry,3229026128,656012⟩,
  ⟨1549,1554,0,.geometry,3236121750,621380⟩,
  ⟨1554,1600,0,.geometry,3211012133,583926⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50624269736 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3262704180,562064⟩,
  ⟨1605,1610,0,.geometry,3234302435,527682⟩,
  ⟨1610,1615,0,.geometry,3236699118,499719⟩,
  ⟨1615,1666,0,.geometry,3269625250,477758⟩,
  ⟨1666,1671,0,.geometry,3288670223,454634⟩,
  ⟨1671,1676,0,.geometry,3265863955,426960⟩,
  ⟨1676,1729,0,.geometry,3318311454,410227⟩,
  ⟨1729,1734,0,.geometry,3309074504,386667⟩,
  ⟨1734,1739,0,.geometry,3332740038,367929⟩,
  ⟨1739,1795,0,.geometry,3336251530,347916⟩,
  ⟨1795,1800,0,.geometry,3346106073,329455⟩,
  ⟨1800,1856,0,.geometry,3369115275,313031⟩,
  ⟨1856,1861,0,.geometry,3364630514,295028⟩,
  ⟨1861,1920,21,.geometry,3428768156,284227⟩,
  ⟨1920,1925,21,.geometry,3448538112,270634⟩,
  ⟨1925,1985,21,.geometry,3390581056,251953⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 53208187757 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3443695102,242198⟩,
  ⟨1991,2051,21,.geometry,3429108997,228157⟩,
  ⟨2051,2058,21,.geometry,3468922229,218307⟩,
  ⟨2058,2117,21,.geometry,2260835857,135783⟩,
  ⟨2117,2122,21,.off,1234083914,0⟩,
  ⟨2122,2180,21,.off,3445293812,0⟩,
  ⟨2180,2184,21,.off,3506927454,0⟩,
  ⟨2184,2244,21,.off,3512746982,0⟩,
  ⟨2244,2306,21,.off,3525442142,0⟩,
  ⟨2306,2369,21,.off,3584094129,0⟩,
  ⟨2369,2433,21,.off,3573574961,0⟩,
  ⟨2433,2497,21,.off,3595027183,0⟩,
  ⟨2497,2561,21,.off,3618014139,0⟩,
  ⟨2561,2625,21,.off,3634778790,0⟩,
  ⟨2625,2689,21,.off,3682161656,0⟩,
  ⟨2689,2754,21,.off,3714774465,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 53230306257 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3746466688,0⟩,
  ⟨2819,2884,21,.off,3784077752,0⟩,
  ⟨2884,3009,21,.off,3791039807,0⟩,
  ⟨3009,3076,21,.off,3847626284,0⟩,
  ⟨3076,3203,21,.off,3912366908,0⟩,
  ⟨3203,3328,21,.off,3937459018,0⟩,
  ⟨3328,3396,21,.off,3965202050,0⟩,
  ⟨3396,3530,21,.off,4039111250,0⟩,
  ⟨3530,3531,20,.off,4061251907,0⟩,
  ⟨3531,3532,20,.off,4118601502,0⟩,
  ⟨3532,3534,20,.off,4114154144,0⟩,
  ⟨3534,3535,20,.off,4170243248,0⟩,
  ⟨3535,3536,20,.off,4189744383,0⟩,
  ⟨3536,3538,20,.off,4242824596,0⟩,
  ⟨3538,3539,20,.off,4268328639,0⟩,
  ⟨3539,3541,20,.off,4283151026,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 64471649202 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4350275908,0⟩,
  ⟨3542,3543,20,.off,4373284353,0⟩,
  ⟨3543,3544,20,.off,1286576390,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 10010136651 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154185465972 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87593946568) (y := 66591519404) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121210747060 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62070301304) (y := 59140445756) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275396213032 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154185465972) (y := 121210747060) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104284482711 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53920531070) (y := 50363951641) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 97469949521 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 49199952422) (y := 48269997099) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 201754432232 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104284482711) (y := 97469949521) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 477150645264 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275396213032) (y := 201754432232) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95788374656 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47818630152) (y := 47969744504) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 99774010531 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 49149740795) (y := 50624269736) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 195562385187 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95788374656) (y := 99774010531) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 106438494014 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 53208187757) (y := 53230306257) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 74481785853 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 64471649202) (y := 10010136651) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 180920279867 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 106438494014) (y := 74481785853) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 376482665054 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 195562385187) (y := 180920279867) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 853633310318 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 477150645264) (y := 376482665054) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 145748519223 ≤ params.sharpMainLo - ticks 853633310318 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 145748519223 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 853633310318) (amount := 145748519223)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G669
