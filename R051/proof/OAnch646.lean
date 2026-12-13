import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G646 and Blocks.VerifiedGroups.V646. -/
namespace Ideal.G646

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1993452083073215836,2065216358063851606,59,4963147⟩
def heads : Array DesignQuote := #[
  ⟨1,4,387290796758995898,129227970215831836,7856166570832021818042180⟩,
  ⟨1,5,750323743302473930,204695748097780874,7297762574375824188818594⟩,
  ⟨2,5,965735378139734493,231491049008675139,7162975402817431657626694⟩,
  ⟨2,6,1759858454581000869,363708052000168439,6740562034808540778623507⟩,
  ⟨2,7,2838218989834580695,533637745118624475,6401187192134731012586758⟩,
  ⟨2,8,4248306947473568267,744431042992158330,6149774107523378710087581⟩,
  ⟨2,9,6038083887708609888,998394762018234075,5969114910394035102939254⟩,
  ⟨2,10,8176379251364600388,1293345038920655983,5812878073454527322465377⟩,
  ⟨2,11,10726532685111026003,1632169170521780483,5692308364449584590965140⟩,
  ⟨2,12,13678792734519290571,2014069686804806724,5591016367678621446785920⟩,
  ⟨2,13,17018985549509690320,2438355886621946447,5500737006182596340666564⟩,
  ⟨2,14,20780304206753476308,2906199754878868722,5423689942953419614585658⟩,
  ⟨3,13,28474818884189744748,3554389581641834329,5316884009121414283994419⟩,
  ⟨3,14,35090834187475414936,4285464258599509186,5221283595560207675284991⟩,
  ⟨3,15,42530923086186604816,5090563296385959210,5140336444433397137231497⟩,
  ⟨4,15,76287017127472679341,7939545401516671390,5068122549357164174444142⟩,
  ⟨5,15,135533692553627040318,12394238408003019402,5032922797678318574019784⟩,
  ⟨6,15,239196716866289833203,19345088064717234521,5016754316137120193437423⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8681248111,158583088⟩,
  ⟨35,66,17,.progression 14,8395322235,148965653⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7634820570,124825501⟩,
  ⟨70,72,17,.progression 14,7198840134,111989377⟩,
  ⟨72,75,17,.progression 14,7001164574,106446587⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 13,6465059043,92005257⟩,
  ⟨79,80,17,.progression 13,6152200945,84058358⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 12,5733364854,73907537⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 11,5258465945,62967730⟩,
  ⟨84,85,17,.progression 10,10002594156,114773727⟩,
  ⟨85,86,17,.progression 10,9446176546,103249852⟩,
  ⟨86,87,17,.progression 9,4513658336,47482500⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87712170616 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,16,.progression 8,7905861961,74327980⟩,
  ⟨90,91,16,.progression 8,3721104015,33244400⟩,
  ⟨91,92,16,.progression 8,3666672136,32353094⟩,
  ⟨92,93,16,.progression 7,6796609627,56271894⟩,
  ⟨93,94,16,.progression 7,3246693388,25870224⟩,
  ⟨94,95,16,.progression 7,3127529848,24165048⟩,
  ⟨95,96,16,.progression 7,5998403726,44801212⟩,
  ⟨96,97,16,.progression 6,5664369054,40349499⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10461797246,69811512⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2417207001,15106011⟩,
  ⟨129,130,16,.progression 5,6764472201,39916070⟩,
  ⟨130,131,16,.progression 5,6443247253,36552759⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66706737159 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2034140522,11055083⟩,
  ⟨132,133,16,.progression 4,3929011109,20789458⟩,
  ⟨133,134,16,.progression 4,5628810600,28669818⟩,
  ⟨134,135,16,.progression 4,3624395216,17941986⟩,
  ⟨135,136,16,.progression 4,1744408031,8373938⟩,
  ⟨136,137,16,.progression 4,6559002437,30009997⟩,
  ⟨137,138,16,.progression 4,1546562706,6770651⟩,
  ⟨138,139,16,.progression 3,4462114915,18930289⟩,
  ⟨139,140,16,.progression 3,4274199262,17508657⟩,
  ⟨140,141,16,.progression 3,4066143104,16008138⟩,
  ⟨141,142,16,.progression 3,3890477777,14800640⟩,
  ⟨142,143,15,.progression 3,3699895282,13555370⟩,
  ⟨143,144,15,.progression 2,4707212582,16606809⟩,
  ⟨144,145,15,.progression 2,5593374787,18934059⟩,
  ⟨145,146,15,.progression 2,3176018211,10289057⟩,
  ⟨146,147,15,.progression 1,3063989110,9649391⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62259648992 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2922533103,8864637⟩,
  ⟨148,149,15,.progression 1,2780591646,8115715⟩,
  ⟨149,150,15,.progression 1,4446751908,12581069⟩,
  ⟨150,151,15,.progression 1,5077563314,13854960⟩,
  ⟨151,152,15,.progression 1,4013040256,10551289⟩,
  ⟨152,153,15,.progression 0,3850369396,9795668⟩,
  ⟨153,154,15,.progression 0,2932507640,7174382⟩,
  ⟨154,155,15,.progression 0,4185093710,9851777⟩,
  ⟨155,156,15,.progression 0,2680604544,6122624⟩,
  ⟨156,157,15,.progression 0,4442150560,9751573⟩,
  ⟨157,158,15,.progression 0,3036603849,6464074⟩,
  ⟨158,159,15,.progression 0,3496530330,7238282⟩,
  ⟨159,160,15,.progression 21,3326561033,6650812⟩,
  ⟨160,161,15,.progression 21,3699065765,7115912⟩,
  ⟨161,162,15,.progression 21,4531059831,8392459⟩,
  ⟨162,163,15,.progression 21,3834097603,6841417⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59394491138 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2752092041,4755050⟩,
  ⟨192,193,15,.progression 21,3494445452,5832685⟩,
  ⟨193,194,15,.progression 21,3340107730,5406862⟩,
  ⟨194,195,15,.progression 21,3616425469,5709499⟩,
  ⟨195,196,14,.progression 21,2282685811,3487385⟩,
  ⟨196,197,14,.progression 21,5063224682,7521474⟩,
  ⟨197,198,14,.progression 21,3101263809,4493802⟩,
  ⟨198,199,14,.progression 21,4279414486,6068064⟩,
  ⟨199,200,14,.progression 21,3125846370,4334758⟩,
  ⟨200,201,14,.progression 20,2992980563,4073382⟩,
  ⟨201,202,14,.progression 20,3136898826,4137696⟩,
  ⟨202,256,14,.progression 20,2996505177,3842875⟩,
  ⟨256,257,14,.progression 20,3899849460,4867802⟩,
  ⟨257,258,14,.progression 20,2739463865,3340189⟩,
  ⟨258,260,14,.progression 20,3549953648,4218500⟩,
  ⟨260,261,14,.progression 20,3837805829,4462367⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54285515608 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2802435531,3196304⟩,
  ⟨262,264,14,.progression 20,2876581799,3222887⟩,
  ⟨264,265,14,.progression 20,4519230695,4990417⟩,
  ⟨265,266,14,.progression 20,2806891329,3058264⟩,
  ⟨266,267,14,.progression 20,3215863773,3467917⟩,
  ⟨267,269,14,.progression 20,2556123598,2734378⟩,
  ⟨269,270,14,.progression 20,3429006599,3649638⟩,
  ⟨270,271,14,.progression 19,3421326384,3615317⟩,
  ⟨271,273,14,.progression 19,3277744000,3403901⟩,
  ⟨273,274,14,.progression 19,3408461125,3479334⟩,
  ⟨274,275,14,.progression 19,3120478441,3140712⟩,
  ⟨275,277,14,.progression 19,3115934871,3100548⟩,
  ⟨277,278,14,.progression 19,3098612567,3053754⟩,
  ⟨278,279,14,.progression 19,3081804690,3016319⟩,
  ⟨279,281,14,.progression 19,3392297238,3304655⟩,
  ⟨281,282,14,.progression 19,2817246788,2739185⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50993212958 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3312663633,3222182⟩,
  ⟨283,284,13,.progression 19,3073323994,2998021⟩,
  ⟨284,286,13,.progression 19,3134792445,3075125⟩,
  ⟨286,287,13,.progression 19,3445750387,3409279⟩,
  ⟨287,288,13,.progression 19,2944480686,2945536⟩,
  ⟨288,290,13,.progression 19,3317558021,3360788⟩,
  ⟨290,291,13,.progression 19,2621631179,2695020⟩,
  ⟨291,320,12,.progression 19,3495309645,3657564⟩,
  ⟨320,322,11,.progression 19,2903005330,3101285⟩,
  ⟨322,323,11,.progression 19,2918466186,3186862⟩,
  ⟨323,325,11,.progression 19,3453143453,3865216⟩,
  ⟨325,326,11,.progression 19,3355557785,3862844⟩,
  ⟨326,327,10,.progression 19,3148579058,3727783⟩,
  ⟨327,328,10,.progression 19,2953397172,3602501⟩,
  ⟨328,330,10,.progression 19,2991726759,3764461⟩,
  ⟨330,331,10,.progression 19,3017164738,3925712⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 50140950650 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2933622919,3952040⟩,
  ⟨332,334,9,.progression 19,3339928364,4658978⟩,
  ⟨334,335,9,.progression 19,3100780600,4487827⟩,
  ⟨335,336,9,.progression 19,3008294188,4523153⟩,
  ⟨336,340,9,.progression 19,2917173694,4562204⟩,
  ⟨340,341,9,.progression 19,3318249017,5395253⟩,
  ⟨341,345,8,.progression 19,3172199494,5372992⟩,
  ⟨345,349,8,.progression 19,2845144448,5028272⟩,
  ⟨349,352,8,.progression 19,3076161844,5666770⟩,
  ⟨352,384,8,.progression 19,3113097378,5980909⟩,
  ⟨384,389,8,.progression 19,2842016866,5712794⟩,
  ⟨389,394,8,.progression 19,3126220145,6551722⟩,
  ⟨394,398,7,.progression 19,3161782168,6938782⟩,
  ⟨398,402,7,.progression 19,3164269159,7264191⟩,
  ⟨402,407,7,.progression 19,3104622191,7463119⟩,
  ⟨407,411,7,.progression 19,2870087285,7210113⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 49184418879 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3064825261,8065003⟩,
  ⟨418,452,7,.progression 19,2912073665,8012285⟩,
  ⟨452,458,7,.progression 19,3215317911,9267360⟩,
  ⟨458,463,7,.progression 18,2903523891,8748662⟩,
  ⟨463,470,6,.progression 18,2964879254,9337250⟩,
  ⟨470,475,6,.progression 18,3329022560,10975456⟩,
  ⟨475,482,6,.progression 18,2994801564,10331458⟩,
  ⟨482,516,6,.progression 18,3045150679,10999144⟩,
  ⟨516,522,6,.geometry,2968161039,10381458⟩,
  ⟨522,528,6,.geometry,2991849172,9920592⟩,
  ⟨528,533,5,.geometry,3288024929,10331561⟩,
  ⟨533,540,5,.geometry,2885891553,8600857⟩,
  ⟨540,546,5,.geometry,2950408612,8343385⟩,
  ⟨546,581,5,.geometry,3086485030,8274985⟩,
  ⟨581,589,5,.geometry,3086420335,7844270⟩,
  ⟨589,596,5,.geometry,3017062517,7265669⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 48850597367 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3131682477,7145082⟩,
  ⟨604,611,5,.geometry,3082648418,6668641⟩,
  ⟨611,647,5,.geometry,2961797134,6063121⟩,
  ⟨647,654,5,.geometry,3020556433,5857021⟩,
  ⟨654,662,4,.geometry,2976294844,5470319⟩,
  ⟨662,674,4,.geometry,3160996143,5506757⟩,
  ⟨674,716,4,.geometry,3042902239,5023272⟩,
  ⟨716,728,4,.geometry,3118428606,4876941⟩,
  ⟨728,769,4,.geometry,3063921902,4541655⟩,
  ⟨769,782,4,.geometry,3023541576,4243152⟩,
  ⟨782,795,4,.geometry,3156704658,4195355⟩,
  ⟨795,837,4,.geometry,3063270345,3855813⟩,
  ⟨837,852,4,.geometry,3080664014,3669920⟩,
  ⟨852,866,4,.geometry,3091379428,3483139⟩,
  ⟨866,910,3,.geometry,3084209096,3286826⟩,
  ⟨910,924,3,.geometry,3072514817,3103680⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 49208502824 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3173320136,3038417⟩,
  ⟨968,981,3,.geometry,3113260143,2823342⟩,
  ⟨981,1024,3,.geometry,3159674022,2713443⟩,
  ⟨1024,1037,3,.geometry,3059986107,2489776⟩,
  ⟨1037,1051,3,.geometry,3218156177,2477706⟩,
  ⟨1051,1097,3,.geometry,3089529583,2251603⟩,
  ⟨1097,1155,3,.geometry,3075561145,2121241⟩,
  ⟨1155,1182,3,.geometry,3187661673,2078345⟩,
  ⟨1182,1238,2,.geometry,3161789352,1952267⟩,
  ⟨1238,1291,2,.geometry,3183804997,1864468⟩,
  ⟨1291,1345,2,.geometry,3129893037,1736993⟩,
  ⟨1345,1372,2,.geometry,3227479931,1697154⟩,
  ⟨1372,1377,2,.geometry,3157795163,1572189⟩,
  ⟨1377,1410,2,.geometry,3141001477,1482279⟩,
  ⟨1410,1415,2,.geometry,3220724389,1438195⟩,
  ⟨1415,1420,1,.geometry,3142766449,1329894⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 50475471093 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,1,.geometry,3229501761,1294281⟩,
  ⟨1425,1429,1,.geometry,3158420582,1198898⟩,
  ⟨1429,1433,1,.geometry,3155046543,1133662⟩,
  ⟨1433,1439,1,.geometry,3263094123,1109627⟩,
  ⟨1439,1443,1,.geometry,3278058707,1054797⟩,
  ⟨1443,1476,1,.geometry,3241504301,986187⟩,
  ⟨1476,1480,1,.geometry,3237670720,931461⟩,
  ⟨1480,1485,1,.geometry,3208539541,872305⟩,
  ⟨1485,1490,1,.geometry,3240932628,833175⟩,
  ⟨1490,1495,1,.geometry,3312375937,803997⟩,
  ⟨1495,1499,0,.geometry,3312798453,761677⟩,
  ⟨1499,1539,0,.geometry,3248802804,707400⟩,
  ⟨1539,1544,0,.geometry,3317452680,684325⟩,
  ⟨1544,1549,0,.geometry,3322918412,648845⟩,
  ⟨1549,1554,0,.geometry,3325266241,614592⟩,
  ⟨1554,1600,0,.geometry,3303703339,577547⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 52170299548 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3361332530,555924⟩,
  ⟨1605,1610,0,.geometry,3336658666,521917⟩,
  ⟨1610,1615,0,.geometry,3343954644,494260⟩,
  ⟨1615,1666,0,.geometry,3383002461,472539⟩,
  ⟨1666,1671,0,.geometry,3407973033,449667⟩,
  ⟨1671,1676,0,.geometry,3389782864,422295⟩,
  ⟨1676,1729,0,.geometry,3449936448,405746⟩,
  ⟨1729,1734,0,.geometry,3446259518,382442⟩,
  ⟨1734,1739,21,.geometry,3472682001,363910⟩,
  ⟨1739,1795,21,.geometry,3467386642,344115⟩,
  ⟨1795,1800,21,.geometry,3468313829,325855⟩,
  ⟨1800,1856,21,.geometry,3482440154,309611⟩,
  ⟨1856,1861,21,.geometry,3467853078,291805⟩,
  ⟨1861,1920,21,.geometry,3531724981,281122⟩,
  ⟨1920,1925,21,.geometry,3556992377,267677⟩,
  ⟨1925,1985,21,.geometry,3502189192,249201⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 55074620504 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1987,21,.geometry,1690065645,115269⟩,
  ⟨1987,1991,21,.off,1871363711,0⟩,
  ⟨1991,2051,21,.off,3552711009,0⟩,
  ⟨2051,2058,21,.off,3599701889,0⟩,
  ⟨2058,2122,21,.off,3633541900,0⟩,
  ⟨2122,2180,21,.off,3587250244,0⟩,
  ⟨2180,2184,21,.off,3657911587,0⟩,
  ⟨2184,2244,21,.off,3670713881,0⟩,
  ⟨2244,2306,21,.off,3690976716,0⟩,
  ⟨2306,2369,21,.off,3759729394,0⟩,
  ⟨2369,2433,21,.off,3756293433,0⟩,
  ⟨2433,2497,21,.off,3786711074,0⟩,
  ⟨2497,2561,21,.off,3819099788,0⟩,
  ⟨2561,2625,21,.off,3845262097,0⟩,
  ⟨2625,2689,21,.off,3904264086,0⟩,
  ⟨2689,2754,21,.off,3948058255,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 55773769978 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3991270462,0⟩,
  ⟨2819,2884,21,.off,4041250568,0⟩,
  ⟨2884,3009,21,.off,4058847547,0⟩,
  ⟨3009,3076,21,.off,4130016825,0⟩,
  ⟨3076,3203,20,.off,4181257672,0⟩,
  ⟨3203,3328,20,.off,4188597335,0⟩,
  ⟨3328,3396,20,.off,4198024934,0⟩,
  ⟨3396,3530,20,.off,4255531037,0⟩,
  ⟨3530,3531,20,.off,4264229301,0⟩,
  ⟨3531,3532,20,.off,4333326455,0⟩,
  ⟨3532,3534,20,.off,4337828014,0⟩,
  ⟨3534,3535,20,.off,4406522486,0⟩,
  ⟨3535,3536,20,.off,4437064122,0⟩,
  ⟨3536,3537,20,.off,1581463988,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4963147 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 4963147 56405230746 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 128966386151 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66706737159) (y := 62259648992) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216678556767 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87712170616) (y := 128966386151) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113680006746 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59394491138) (y := 54285515608) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 101134163608 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 50993212958) (y := 50140950650) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 214814170354 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113680006746) (y := 101134163608) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 431492727121 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216678556767) (y := 214814170354) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 98035016246 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 49184418879) (y := 48850597367) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 99683973917 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 49208502824) (y := 50475471093) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 197718990163 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 98035016246) (y := 99683973917) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1244660 (atoms : Atoms) : Ideal.Paid params 261220 1244660 107244920052 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1244660)
    (x := 52170299548) (y := 55074620504) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1244660_4963147 (atoms : Atoms) : Ideal.Paid params 1244660 4963147 112179000724 [] :=
  Ideal.Paid.append (o := params) (a := 1244660) (b := 2587549) (c := 4963147)
    (x := 55773769978) (y := 56405230746) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_4963147 (atoms : Atoms) : Ideal.Paid params 261220 4963147 219423920776 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1244660) (c := 4963147)
    (x := 107244920052) (y := 112179000724) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1244660 atoms) (M1244660_4963147 atoms)

private theorem M11515_4963147 (atoms : Atoms) : Ideal.Paid params 11515 4963147 417142910939 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 4963147)
    (x := 197718990163) (y := 219423920776) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_4963147 atoms)

private theorem M59_4963147 (atoms : Atoms) : Ideal.Paid params 59 4963147 848635638060 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 4963147)
    (x := 431492727121) (y := 417142910939) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_4963147 atoms)

private theorem budget : ticks 150574870687 ≤ params.sharpMainLo - ticks 848635638060 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 150574870687 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 848635638060) (amount := 150574870687)
    valid logRange (M59_4963147 atoms) budget

end Ideal.G646
