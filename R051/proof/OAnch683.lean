import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G683 and Blocks.VerifiedGroups.V683. -/
namespace Ideal.G683

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3842473835105665835,3888583521126933825,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,278955296131397214,93079483338473154,7856166567427339584825598⟩,
  ⟨1,5,540438306083411136,147436924395717975,7297762571213141428061034⟩,
  ⟨2,5,695593598749325160,166736869759863327,7162975399713162562635104⟩,
  ⟨2,6,1267579404948705452,261969274218862189,6740562031887335939737772⟩,
  ⟨2,7,2044293919108803091,384365130262366257,6401187189360603439290343⟩,
  ⟨2,8,3059942903041796082,536193958220523522,6149774104858207795825419⟩,
  ⟨2,9,4349071797105693369,719117296830451503,5969114907807157737214761⟩,
  ⟨2,10,5889229272745247740,931562167230912461,5812878070935359415050596⟩,
  ⟨2,11,7726037198516423318,1175608212830534564,5692308361982668827444215⟩,
  ⟨2,12,9852471859465140475,1450681037103412671,5591016365255603309246290⟩,
  ⟨2,13,12258324206220213132,1756283146311387415,5500737003798703205803538⟩,
  ⟨2,14,14967502331716186924,2093258690132875719,5423689940602916908111946⟩,
  ⟨3,13,20509657366563074634,2560132650000735544,5316884006817198817237599⟩,
  ⟨3,14,25274997827539366190,3086706371613867494,5221283593297423233011340⟩,
  ⟨3,15,30633896652092040892,3666597879220971394,5140336442205693331905411⟩,
  ⟨4,15,54947516626117434932,5718644212094770840,5068122547160756213387735⟩,
  ⟨5,15,97621326902491702224,8927241567471795285,5032922795497165377239831⟩,
  ⟨6,15,172287056331719654274,13933754427882724640,5016754313962974045368197⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8672388692,156242142⟩,
  ⟨35,66,17,.progression 14,8386443202,146614799⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7625888261,122447268⟩,
  ⟨70,72,17,.progression 14,7189875385,109594335⟩,
  ⟨72,75,17,.progression 14,6992183698,104043361⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6456033550,89707874⟩,
  ⟨79,80,17,.progression 14,6143147564,81878599⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5724271593,71949365⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 13,5249324425,61407912⟩,
  ⟨84,85,17,.progression 12,9984254844,112123758⟩,
  ⟨85,86,17,.progression 11,9427773784,100861362⟩,
  ⟨86,87,17,.progression 11,4504431661,46362548⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87559249982 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 10,7889425124,72551791⟩,
  ⟨90,91,17,.progression 9,3713640058,32435052⟩,
  ⟨91,92,17,.progression 9,3659385554,31559143⟩,
  ⟨92,93,17,.progression 8,6783785146,54866959⟩,
  ⟨93,94,17,.progression 8,3240775598,25213912⟩,
  ⟨94,95,16,.progression 8,3121983370,23543413⟩,
  ⟨95,96,16,.progression 7,5987280783,43602722⟩,
  ⟨96,97,16,.progression 7,5653205692,39210911⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 7,10439356638,67816669⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2411568753,14681126⟩,
  ⟨129,130,16,.progression 6,6747483671,38799960⟩,
  ⟨130,131,16,.progression 5,6426206978,35514128⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66553893151 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2028441169,10706577⟩,
  ⟨132,133,16,.progression 5,3917587461,20091776⟩,
  ⟨133,134,16,.progression 5,5611626078,27722709⟩,
  ⟨134,135,16,.progression 5,3612914097,17356914⟩,
  ⟨135,136,16,.progression 5,1738653908,8105034⟩,
  ⟨136,137,16,.progression 4,6535898058,29007683⟩,
  ⟨137,138,16,.progression 4,1540765867,6518296⟩,
  ⟨138,139,16,.progression 4,4444682660,18225487⟩,
  ⟨139,140,16,.progression 4,4256721009,16876458⟩,
  ⟨140,141,16,.progression 4,4048611592,15452678⟩,
  ⟨141,142,16,.progression 3,3872899032,14288333⟩,
  ⟨142,143,16,.progression 3,3682640075,13039938⟩,
  ⟨143,144,16,.progression 3,4685795117,15985357⟩,
  ⟨144,145,16,.progression 3,5568648493,18267104⟩,
  ⟨145,146,16,.progression 3,3162450204,9953545⟩,
  ⟨146,147,16,.progression 2,3051210714,9331440⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62010474863 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,16,.progression 2,2910752270,8560195⟩,
  ⟨148,149,16,.progression 2,2769812568,7824066⟩,
  ⟨149,150,15,.progression 2,4429029339,12111005⟩,
  ⟨150,151,15,.progression 1,5056228562,13288784⟩,
  ⟨151,152,15,.progression 1,3995201127,10076385⟩,
  ⟨152,153,15,.progression 1,3832483156,9367902⟩,
  ⟨153,154,15,.progression 1,2918153875,6880334⟩,
  ⟨154,155,15,.progression 1,4163495010,9477045⟩,
  ⟨155,156,15,.progression 0,2666168898,5887111⟩,
  ⟨156,157,15,.progression 0,4416801169,9336602⟩,
  ⟨157,158,15,.progression 0,3018446948,6166037⟩,
  ⟨158,159,15,.progression 0,3474685393,6878801⟩,
  ⟨159,160,15,.progression 0,3304647700,6306908⟩,
  ⟨160,161,15,.progression 0,3673423206,6776391⟩,
  ⟨161,162,15,.progression 0,4497990881,8028689⟩,
  ⟨162,163,15,.progression 21,3804612527,6567050⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59065465934 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2729917680,4548114⟩,
  ⟨192,193,15,.progression 21,3464789628,5555044⟩,
  ⟨193,194,15,.progression 21,3310368557,5127623⟩,
  ⟨194,195,15,.progression 21,3582889333,5393830⟩,
  ⟨195,196,15,.progression 21,2261459151,3275497⟩,
  ⟨196,197,15,.progression 21,5017442099,7023966⟩,
  ⟨197,198,15,.progression 21,3074022227,4172069⟩,
  ⟨198,199,15,.progression 21,4242920693,5600731⟩,
  ⟨199,200,15,.progression 21,3100143716,3972999⟩,
  ⟨200,201,15,.progression 21,2969175845,3717987⟩,
  ⟨201,202,14,.progression 21,3112028586,3805775⟩,
  ⟨202,256,14,.progression 21,2971560700,3561841⟩,
  ⟨256,257,14,.progression 21,3865730988,4549089⟩,
  ⟨257,258,14,.progression 20,2714373706,3108520⟩,
  ⟨258,260,14,.progression 20,3515626584,3900555⟩,
  ⟨260,261,14,.progression 20,3798782800,4099891⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53802645824 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2772505229,2917514⟩,
  ⟨262,264,14,.progression 20,2844249119,2920854⟩,
  ⟨264,265,14,.progression 20,4465959305,4491465⟩,
  ⟨265,266,14,.progression 20,2772039604,2730892⟩,
  ⟨266,267,14,.progression 20,3173916751,3072826⟩,
  ⟨267,269,14,.progression 20,2521061167,2403220⟩,
  ⟨269,270,14,.progression 20,3379784066,3183589⟩,
  ⟨270,271,14,.progression 20,3369597861,3138785⟩,
  ⟨271,273,14,.progression 20,3225872548,2982246⟩,
  ⟨273,274,14,.progression 20,3351699359,3080322⟩,
  ⟨274,275,14,.progression 19,3065921412,2808478⟩,
  ⟨275,277,14,.progression 19,3058844187,2751933⟩,
  ⟨277,278,14,.progression 19,3038965022,2688480⟩,
  ⟨278,279,14,.progression 19,3019592299,2634289⟩,
  ⟨279,281,14,.progression 19,3320295098,2861231⟩,
  ⟨281,282,14,.progression 19,2754672648,2352820⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50181994619 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3235421422,2743924⟩,
  ⟨283,284,14,.progression 19,2998744273,2532200⟩,
  ⟨284,286,14,.progression 19,3057437506,2576636⟩,
  ⟨286,287,14,.progression 19,3359111188,2831969⟩,
  ⟨287,288,14,.progression 19,2869014855,2426071⟩,
  ⟨288,290,14,.progression 19,3230941311,2746403⟩,
  ⟨290,291,14,.progression 19,2551873908,2185469⟩,
  ⟨291,320,14,.progression 19,3402991940,2943460⟩,
  ⟨320,322,13,.progression 19,2826134920,2476907⟩,
  ⟨322,323,13,.progression 19,2842648931,2527910⟩,
  ⟨323,325,13,.progression 19,3365326413,3045022⟩,
  ⟨325,326,13,.progression 19,3272251235,3022195⟩,
  ⟨326,327,13,.progression 19,3072918000,2898701⟩,
  ⟨327,328,12,.progression 19,2884956392,2785184⟩,
  ⟨328,330,12,.progression 19,2923838079,2894655⟩,
  ⟨330,331,11,.progression 19,2948039046,3002769⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 48885288894 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2865106699,3007999⟩,
  ⟨332,334,11,.progression 19,3260757771,3530243⟩,
  ⟨334,335,11,.progression 19,3028209952,3386265⟩,
  ⟨335,336,10,.progression 19,2936976130,3399474⟩,
  ⟨336,340,10,.progression 19,2846915799,3416186⟩,
  ⟨340,341,10,.progression 19,3237064171,4026617⟩,
  ⟨341,345,10,.progression 19,3095155388,3997529⟩,
  ⟨345,349,10,.progression 19,2777363738,3730156⟩,
  ⟨349,352,9,.progression 19,3002528212,4192968⟩,
  ⟨352,384,9,.progression 19,3037653431,4414884⟩,
  ⟨384,389,9,.progression 19,2772199816,4207185⟩,
  ⟨389,394,9,.progression 19,3048430962,4815641⟩,
  ⟨394,398,8,.progression 19,3083507475,5090362⟩,
  ⟨398,402,8,.progression 19,3085300167,5320088⟩,
  ⟨402,407,8,.progression 19,3026481412,5457221⟩,
  ⟨407,411,8,.progression 19,2797241671,5265043⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 47968150655 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,8,.progression 19,2986325191,5881643⟩,
  ⟨418,452,8,.progression 19,2836809249,5836560⟩,
  ⟨452,458,7,.progression 19,3130168078,6743558⟩,
  ⟨458,463,7,.progression 19,2822933346,6370948⟩,
  ⟨463,470,7,.progression 19,2881383218,6808646⟩,
  ⟨470,475,7,.progression 19,3234931298,8013070⟩,
  ⟨475,482,7,.progression 18,2909840956,7544560⟩,
  ⟨482,516,7,.progression 18,2958422389,8021699⟩,
  ⟨516,522,7,.progression 18,2883289008,8167971⟩,
  ⟨522,528,7,.progression 18,2905943652,8604293⟩,
  ⟨528,533,6,.progression 18,3195344246,9906022⟩,
  ⟨533,540,6,.geometry,2804699843,8729917⟩,
  ⟨540,546,6,.geometry,2867563583,8468582⟩,
  ⟨546,581,6,.geometry,2999997077,8399155⟩,
  ⟨581,589,6,.geometry,3000118780,7961978⟩,
  ⟨589,596,6,.geometry,2932888570,7374694⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47473491780 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3042611446,7252298⟩,
  ⟨604,611,5,.geometry,2990887735,6768707⟩,
  ⟨611,647,5,.geometry,2869415746,6154102⟩,
  ⟨647,654,5,.geometry,2921964546,5944909⟩,
  ⟨654,662,5,.geometry,2876651143,5552404⟩,
  ⟨662,674,5,.geometry,3056039042,5589389⟩,
  ⟨674,716,5,.geometry,2942739985,5098649⟩,
  ⟨716,728,5,.geometry,3016713694,4950123⟩,
  ⟨728,769,5,.geometry,2964926893,4609805⟩,
  ⟨769,782,5,.geometry,2926834511,4306823⟩,
  ⟨782,795,4,.geometry,3056734693,4258309⟩,
  ⟨795,837,4,.geometry,2961758066,3913671⟩,
  ⟨837,852,4,.geometry,2973829116,3724989⟩,
  ⟨852,866,4,.geometry,2979190744,3535405⟩,
  ⟨866,910,4,.geometry,2967161207,3336147⟩,
  ⟨910,924,4,.geometry,2957716431,3150252⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 47583320980 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3056690226,3084010⟩,
  ⟨968,981,4,.geometry,3000834562,2865707⟩,
  ⟨981,1024,4,.geometry,3047680433,2754160⟩,
  ⟨1024,1037,4,.geometry,2953619163,2527136⟩,
  ⟨1037,1051,4,.geometry,3108623790,2514885⟩,
  ⟨1051,1097,3,.geometry,2982193431,2285390⟩,
  ⟨1097,1155,3,.geometry,2963800751,2153071⟩,
  ⟨1155,1182,3,.geometry,3066462892,2109531⟩,
  ⟨1182,1238,3,.geometry,3040529175,1981562⟩,
  ⟨1238,1291,3,.geometry,3064804267,1892446⟩,
  ⟨1291,1345,3,.geometry,3016121847,1763057⟩,
  ⟨1345,1372,3,.geometry,3113611150,1722621⟩,
  ⟨1372,1377,3,.geometry,3049934006,1595780⟩,
  ⟨1377,1410,3,.geometry,3037297744,1504522⟩,
  ⟨1410,1415,2,.geometry,3117060780,1459776⟩,
  ⟨1415,1420,2,.geometry,3038831748,1349849⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 48691659468 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3120430937,1313703⟩,
  ⟨1425,1429,2,.geometry,3049453938,1216888⟩,
  ⟨1429,1433,2,.geometry,3043793941,1150673⟩,
  ⟨1433,1439,2,.geometry,3145448495,1126277⟩,
  ⟨1439,1443,2,.geometry,3157181643,1070624⟩,
  ⟨1443,1476,1,.geometry,3118340348,1000985⟩,
  ⟨1476,1480,1,.geometry,3109052791,945438⟩,
  ⟨1480,1485,1,.geometry,3075285645,885395⟩,
  ⟨1485,1490,1,.geometry,3100370588,845677⟩,
  ⟨1490,1495,1,.geometry,3162270086,816062⟩,
  ⟨1495,1499,1,.geometry,3165783634,773106⟩,
  ⟨1499,1539,1,.geometry,3108708808,718014⟩,
  ⟨1539,1544,1,.geometry,3178686870,694593⟩,
  ⟨1544,1549,1,.geometry,3188436605,658581⟩,
  ⟨1549,1554,1,.geometry,3195365132,623814⟩,
  ⟨1554,1600,1,.geometry,3179509346,586213⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50112544850 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3234195229,564266⟩,
  ⟨1605,1610,0,.geometry,3204715923,529749⟩,
  ⟨1610,1615,0,.geometry,3205696444,501676⟩,
  ⟨1615,1666,0,.geometry,3236853077,479629⟩,
  ⟨1666,1671,0,.geometry,3254185230,456415⟩,
  ⟨1671,1676,0,.geometry,3230044659,428632⟩,
  ⟨1676,1729,0,.geometry,3280264680,411834⟩,
  ⟨1729,1734,0,.geometry,3269420582,388181⟩,
  ⟨1734,1739,0,.geometry,3291010673,369370⟩,
  ⟨1739,1795,0,.geometry,3292625287,349279⟩,
  ⟨1795,1800,0,.geometry,3300422844,330745⟩,
  ⟨1800,1856,0,.geometry,3321104552,314257⟩,
  ⟨1856,1861,0,.geometry,3314622399,296183⟩,
  ⟨1861,1920,0,.geometry,3383559008,285340⟩,
  ⟨1920,1925,0,.geometry,3416051385,271694⟩,
  ⟨1925,1985,21,.geometry,3358320242,252940⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 52599322404 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3409404516,243147⟩,
  ⟨1991,2051,21,.geometry,3393381301,229051⟩,
  ⟨2051,2058,21,.geometry,3431119803,219162⟩,
  ⟨2058,2122,21,.geometry,3455897181,208808⟩,
  ⟨2122,2176,21,.geometry,2704238163,155370⟩,
  ⟨2176,2180,21,.off,699444459,0⟩,
  ⟨2180,2184,21,.off,3463284837,0⟩,
  ⟨2184,2244,21,.off,3467085966,0⟩,
  ⟨2244,2306,21,.off,3477593657,0⟩,
  ⟨2306,2369,21,.off,3533325996,0⟩,
  ⟨2369,2433,21,.off,3520759396,0⟩,
  ⟨2433,2497,21,.off,3539620126,0⟩,
  ⟨2497,2561,21,.off,3559889462,0⟩,
  ⟨2561,2625,21,.off,3573937680,0⟩,
  ⟨2625,2689,21,.off,3617961989,0⟩,
  ⟨2689,2754,21,.off,3647342777,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 52495342847 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3675705099,0⟩,
  ⟨2819,2884,21,.off,3709740838,0⟩,
  ⟨2884,3009,21,.off,3713628822,0⟩,
  ⟨3009,3076,21,.off,3766000077,0⟩,
  ⟨3076,3203,21,.off,3826184214,0⟩,
  ⟨3203,3328,21,.off,3847431697,0⟩,
  ⟨3328,3396,21,.off,3871144646,0⟩,
  ⟨3396,3530,21,.off,3939792528,0⟩,
  ⟨3530,3531,21,.off,3963971129,0⟩,
  ⟨3531,3532,21,.off,4045095431,0⟩,
  ⟨3532,3534,20,.off,4049500245,0⟩,
  ⟨3534,3535,20,.off,4101945713,0⟩,
  ⟨3535,3536,20,.off,4118255544,0⟩,
  ⟨3536,3538,20,.off,4167443406,0⟩,
  ⟨3538,3539,20,.off,4189389756,0⟩,
  ⟨3539,3541,20,.off,4200745456,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 63185974601 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4263238665,0⟩,
  ⟨3542,3543,20,.off,4282354914,0⟩,
  ⟨3543,3544,20,.off,1259155245,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 9804748824 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154113143133 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87559249982) (y := 66553893151) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121075940797 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62010474863) (y := 59065465934) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275189083930 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154113143133) (y := 121075940797) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 103984640443 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53802645824) (y := 50181994619) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 96853439549 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 48885288894) (y := 47968150655) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 200838079992 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 103984640443) (y := 96853439549) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 476027163922 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275189083930) (y := 200838079992) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95056812760 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47473491780) (y := 47583320980) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 98804204318 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 48691659468) (y := 50112544850) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 193861017078 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95056812760) (y := 98804204318) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 105094665251 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 52599322404) (y := 52495342847) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 72990723425 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 63185974601) (y := 9804748824) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 178085388676 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 105094665251) (y := 72990723425) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 371946405754 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 193861017078) (y := 178085388676) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 847973569676 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 476027163922) (y := 371946405754) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 151457780114 ≤ params.sharpMainLo - ticks 847973569676 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 151457780114 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 847973569676) (amount := 151457780114)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G683
