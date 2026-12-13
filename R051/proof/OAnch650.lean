import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G650 and Blocks.VerifiedGroups.V650. -/
namespace Ideal.G650

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2202009600000000000,2254857830400000000,59,5632742⟩
def heads : Array DesignQuote := #[
  ⟨1,4,368494043703657949,122956026406863755,7856166570241292371419724⟩,
  ⟨1,5,713907566628397146,194761054951554530,7297762573827082864627636⟩,
  ⟨2,5,918864423770033861,220255874075287434,7162975402278825397470925⟩,
  ⟨2,6,1674445569092873823,346055863691365064,6740562034301697085220875⟩,
  ⟨2,7,2700469005919961963,507738197627949686,6401187191653405962558442⟩,
  ⟨2,8,4042119822135229387,708300864181021110,6149774107060958186969058⟩,
  ⟨2,9,5745031813808480964,949938720836993915,5969114909945198903241736⟩,
  ⟨2,10,7779547251984637089,1230573895830116221,5812878073017439053440560⟩,
  ⟨2,11,10205931659901316039,1552953554063939366,5692308364021562331022202⟩,
  ⟨2,12,13014906859575131018,1916318929891361708,5591016367258215645157646⟩,
  ⟨2,13,16192986913701784655,2320012844619373798,5500737005768978923268326⟩,
  ⟨2,14,19771753907651937624,2765150402097159500,5423689942545595604011842⟩,
  ⟨3,13,27092823387864099734,3381881016398518105,5316884008721621341705589⟩,
  ⟨3,14,33387737317550665448,4077473751742625122,5221283595167603223577504⟩,
  ⟨3,15,40466729292738211626,4843498153308933839,5140336444046879352012008⟩,
  ⟨4,15,72584506701041914952,7554207904193952566,5068122548976076375197101⟩,
  ⟨5,15,128955706863976657840,11792697064282173400,5032922797299877552898310⟩,
  ⟨6,15,227587555015449188970,18406194533241018734,5016754315759894930417237⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8679710957,158176922⟩,
  ⟨35,66,17,.progression 14,8393781678,148557768⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7633270770,124412866⟩,
  ⟨70,72,17,.progression 14,7197284705,111573825⟩,
  ⟨72,75,17,.progression 14,6999606347,106029615⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 13,6463493075,91654337⟩,
  ⟨79,80,17,.progression 13,6150630138,83705337⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 12,5731787128,73615320⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 11,5256879846,62738473⟩,
  ⟨84,85,17,.progression 10,9999412193,114390644⟩,
  ⟨85,86,17,.progression 10,9442983575,102864029⟩,
  ⟨86,87,17,.progression 10,4512057462,47307904⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87685924914 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,16,.progression 8,7903966151,74070458⟩,
  ⟨90,91,16,.progression 8,3720152413,33114675⟩,
  ⟨91,92,16,.progression 8,3665719578,32223128⟩,
  ⟨92,93,16,.progression 7,6794695216,56067135⟩,
  ⟨93,94,16,.progression 7,3245733368,25767265⟩,
  ⟨94,95,16,.progression 7,3126567506,24061611⟩,
  ⟨95,96,16,.progression 7,5996473840,44593268⟩,
  ⟨96,97,16,.progression 6,5662432155,40190513⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10457903688,69490401⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2416228736,15046808⟩,
  ⟨129,130,16,.progression 5,6761524606,39736931⟩,
  ⟨130,131,16,.progression 5,6440290680,36372551⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66682422681 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2033151656,10994615⟩,
  ⟨132,133,16,.progression 5,3927029049,20670300⟩,
  ⟨133,134,16,.progression 4,5625828999,28541518⟩,
  ⟨134,135,16,.progression 4,3622403184,17856088⟩,
  ⟨135,136,16,.progression 4,1743409661,8330788⟩,
  ⟨136,137,16,.progression 4,6554993712,29836091⟩,
  ⟨137,138,16,.progression 4,1545556925,6726866⟩,
  ⟨138,139,16,.progression 3,4459090332,18842883⟩,
  ⟨139,140,16,.progression 3,4271166697,17420786⟩,
  ⟨140,141,16,.progression 3,4063101299,15919728⟩,
  ⟨141,142,16,.progression 3,3887427777,14711752⟩,
  ⟨142,143,16,.progression 3,3697213077,13465940⟩,
  ⟨143,144,15,.progression 2,4704796724,16533485⟩,
  ⟨144,145,15,.progression 2,5590345009,18841826⟩,
  ⟨145,146,15,.progression 2,3174193855,10233340⟩,
  ⟨146,147,15,.progression 2,3062160493,9598021⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62220392476 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2920698903,8816374⟩,
  ⟨148,149,15,.progression 1,2778751562,8067150⟩,
  ⟨149,150,15,.progression 1,4443676953,12499709⟩,
  ⟨150,151,15,.progression 1,5073861628,13756725⟩,
  ⟨151,152,15,.progression 1,4009945078,10468891⟩,
  ⟨152,153,15,.progression 0,3847266043,9745480⟩,
  ⟨153,154,15,.progression 0,2930017189,7133980⟩,
  ⟨154,155,15,.progression 0,4181346228,9790791⟩,
  ⟨155,156,15,.progression 0,2678099887,6081762⟩,
  ⟨156,157,15,.progression 0,4437752314,9679574⟩,
  ⟨157,158,15,.progression 0,3033453536,6412363⟩,
  ⟨158,159,15,.progression 0,3492740124,7175911⟩,
  ⟨159,160,15,.progression 0,3322758960,6605853⟩,
  ⟨160,161,15,.progression 21,3694616652,7074781⟩,
  ⟨161,162,15,.progression 21,4525322202,8339243⟩,
  ⟨162,163,15,.progression 21,3828981795,6793813⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59337731454 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2748244678,4719145⟩,
  ⟨192,193,15,.progression 21,3489300018,5784513⟩,
  ⟨193,194,15,.progression 21,3334947835,5358412⟩,
  ⟨194,195,15,.progression 21,3610606781,5654729⟩,
  ⟨195,196,15,.progression 21,2279999562,3450622⟩,
  ⟨196,197,14,.progression 21,5057817425,7435154⟩,
  ⟨197,198,14,.progression 21,3097776662,4437980⟩,
  ⟨198,199,14,.progression 21,4274362377,5986979⟩,
  ⟨199,200,14,.progression 21,3121946962,4271991⟩,
  ⟨200,201,14,.progression 21,2989070075,4018558⟩,
  ⟨201,202,14,.progression 20,3132583715,4098186⟩,
  ⟨202,256,14,.progression 20,2992177185,3803134⟩,
  ⟨256,257,14,.progression 20,3893929734,4813287⟩,
  ⟨257,258,14,.progression 20,2735110597,3299993⟩,
  ⟨258,260,14,.progression 20,3543997730,4163335⟩,
  ⟨260,261,14,.progression 20,3831035137,4399476⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54208601967 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2797242473,3147932⟩,
  ⟨262,264,14,.progression 20,2870971917,3170483⟩,
  ⟨264,265,14,.progression 20,4509987842,4903847⟩,
  ⟨265,266,14,.progression 20,2800844380,3001463⟩,
  ⟨266,267,14,.progression 20,3208585754,3399366⟩,
  ⟨267,269,14,.progression 20,2550040090,2676921⟩,
  ⟨269,270,14,.progression 20,3420466243,3568777⟩,
  ⟨270,271,14,.progression 20,3412351225,3544722⟩,
  ⟨271,273,14,.progression 19,3268744043,3349415⟩,
  ⟨273,274,14,.progression 19,3398612674,3419531⟩,
  ⟨274,275,14,.progression 19,3111012523,3083067⟩,
  ⟨275,277,14,.progression 19,3106029351,3040062⟩,
  ⟨277,278,14,.progression 19,3088263419,2990377⟩,
  ⟨278,279,14,.progression 19,3071010528,2950035⟩,
  ⟨279,281,14,.progression 19,3379804506,3227719⟩,
  ⟨281,282,14,.progression 19,2806389861,2672149⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50852502695 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3299261722,3139202⟩,
  ⟨283,284,14,.progression 19,3060762617,2917199⟩,
  ⟨284,286,13,.progression 19,3123207412,2988635⟩,
  ⟨286,287,13,.progression 19,3432369940,3309112⟩,
  ⟨287,288,13,.progression 19,2932473063,2855406⟩,
  ⟨288,290,13,.progression 19,3303391803,3254189⟩,
  ⟨290,291,13,.progression 19,2609911347,2606610⟩,
  ⟨291,320,13,.progression 19,3481543939,3533663⟩,
  ⟨320,322,12,.progression 19,2891878772,2992952⟩,
  ⟨322,323,11,.progression 19,2908879476,3072530⟩,
  ⟨323,325,11,.progression 19,3441238261,3722908⟩,
  ⟨325,326,11,.progression 19,3343384959,3716987⟩,
  ⟨326,327,11,.progression 19,3137264737,3583933⟩,
  ⟨327,328,10,.progression 19,2943614167,3460692⟩,
  ⟨328,330,10,.progression 19,2981337708,3613545⟩,
  ⟨330,331,10,.progression 19,3006165141,3765577⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49949218204 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2922396340,3788244⟩,
  ⟨332,334,10,.progression 19,3326879304,4463137⟩,
  ⟨334,335,9,.progression 19,3090128583,4296701⟩,
  ⟨335,336,9,.progression 19,2997450693,4328189⟩,
  ⟨336,340,9,.progression 19,2906137439,4363364⟩,
  ⟨340,341,9,.progression 19,3305095100,5157788⟩,
  ⟨341,345,9,.progression 19,3160909741,5134342⟩,
  ⟨345,349,8,.progression 19,2835208695,4803043⟩,
  ⟨349,352,8,.progression 19,3064902796,5411058⟩,
  ⟨352,384,8,.progression 19,3101156361,5709196⟩,
  ⟨384,389,8,.progression 19,2830559428,5451563⟩,
  ⟨389,394,8,.progression 19,3113032767,6250503⟩,
  ⟨394,398,8,.progression 19,3150261059,6618072⟩,
  ⟨398,402,7,.progression 19,3152787434,6926879⟩,
  ⟨402,407,7,.progression 19,3092797185,7115085⟩,
  ⟨407,411,7,.progression 19,2858640709,6872633⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48995033431 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3051999532,7686179⟩,
  ⟨418,452,7,.progression 19,2899314709,7634786⟩,
  ⟨452,458,7,.progression 19,3200543988,8829468⟩,
  ⟨458,463,7,.progression 18,2889541027,8344397⟩,
  ⟨463,470,7,.progression 18,2952671430,8903783⟩,
  ⟨470,475,6,.progression 18,3315633146,10463743⟩,
  ⟨475,482,6,.progression 18,2982171747,9847917⟩,
  ⟨482,516,6,.progression 18,3031681320,10482542⟩,
  ⟨516,522,6,.geometry,2954411324,10403085⟩,
  ⟨522,528,6,.geometry,2977333605,9941258⟩,
  ⟨528,533,6,.geometry,3275098229,10353084⟩,
  ⟨533,540,5,.geometry,2874633573,8618774⟩,
  ⟨540,546,5,.geometry,2938344926,8360766⟩,
  ⟨546,581,5,.geometry,3073253039,8292223⟩,
  ⟨581,589,5,.geometry,3072551432,7860612⟩,
  ⟨589,596,5,.geometry,3002852773,7280805⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 48635339222 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3116228206,7159967⟩,
  ⟨604,611,5,.geometry,3066727479,6682533⟩,
  ⟨611,647,5,.geometry,2945768500,6075752⟩,
  ⟨647,654,5,.geometry,3003450246,5869223⟩,
  ⟨654,662,5,.geometry,2960688792,5481715⟩,
  ⟨662,674,4,.geometry,3147237078,5518229⟩,
  ⟨674,716,4,.geometry,3029016553,5033736⟩,
  ⟨716,728,4,.geometry,3103513100,4887101⟩,
  ⟨728,769,4,.geometry,3048574892,4551116⟩,
  ⟨769,782,4,.geometry,3007673582,4251992⟩,
  ⟨782,795,4,.geometry,3139359367,4204095⟩,
  ⟨795,837,4,.geometry,3045657455,3863845⟩,
  ⟨837,852,4,.geometry,3062127623,3677565⟩,
  ⟨852,866,4,.geometry,3071914128,3490395⟩,
  ⟨866,910,4,.geometry,3063914163,3293673⟩,
  ⟨910,924,3,.geometry,3058470211,3110145⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 48947472457 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3158123693,3044747⟩,
  ⟨968,981,3,.geometry,3097637632,2829223⟩,
  ⟨981,1024,3,.geometry,3143064696,2719096⟩,
  ⟨1024,1037,3,.geometry,3043151718,2494962⟩,
  ⟨1037,1051,3,.geometry,3199616312,2482867⟩,
  ⟨1051,1097,3,.geometry,3070906222,2256294⟩,
  ⟨1097,1155,3,.geometry,3056170156,2125660⟩,
  ⟨1155,1182,3,.geometry,3166633077,2082674⟩,
  ⟨1182,1238,3,.geometry,3144550532,1956334⟩,
  ⟨1238,1291,2,.geometry,3169716408,1868353⟩,
  ⟨1291,1345,2,.geometry,3115375864,1740611⟩,
  ⟨1345,1372,2,.geometry,3211793751,1700689⟩,
  ⟨1372,1377,2,.geometry,3141710219,1575464⟩,
  ⟨1377,1410,2,.geometry,3124256985,1485367⟩,
  ⟨1410,1415,2,.geometry,3202738233,1441191⟩,
  ⟨1415,1420,2,.geometry,3126360448,1332664⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 50204942142 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,1,.geometry,3212544827,1296977⟩,
  ⟨1425,1429,1,.geometry,3141058343,1201395⟩,
  ⟨1429,1433,1,.geometry,3136888858,1136024⟩,
  ⟨1433,1439,1,.geometry,3243439856,1111938⟩,
  ⟨1439,1443,1,.geometry,3257403180,1056994⟩,
  ⟨1443,1476,1,.geometry,3220134737,988241⟩,
  ⟨1476,1480,1,.geometry,3215354864,933401⟩,
  ⟨1480,1485,1,.geometry,3185419321,874122⟩,
  ⟨1485,1490,1,.geometry,3216544409,834911⟩,
  ⟨1490,1495,1,.geometry,3286331819,805672⟩,
  ⟨1495,1499,1,.geometry,3295725505,763264⟩,
  ⟨1499,1539,0,.geometry,3231820070,708873⟩,
  ⟨1539,1544,0,.geometry,3299299201,685750⟩,
  ⟨1544,1549,0,.geometry,3303880226,650196⟩,
  ⟨1549,1554,0,.geometry,3305328417,615872⟩,
  ⟨1554,1600,0,.geometry,3282972265,578750⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 51848388278 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3339273571,557082⟩,
  ⟨1605,1610,0,.geometry,3313765938,523004⟩,
  ⟨1610,1615,0,.geometry,3319966153,495290⟩,
  ⟨1615,1666,0,.geometry,3357644810,473523⟩,
  ⟨1666,1671,0,.geometry,3381290077,450604⟩,
  ⟨1671,1676,0,.geometry,3362067484,423175⟩,
  ⟨1676,1729,0,.geometry,3420497545,406591⟩,
  ⟨1729,1734,0,.geometry,3415577075,383239⟩,
  ⟨1734,1739,0,.geometry,3444816839,364668⟩,
  ⟨1739,1795,21,.geometry,3448538750,344832⟩,
  ⟨1795,1800,21,.geometry,3448573939,326534⟩,
  ⟨1800,1856,21,.geometry,3461691073,310256⟩,
  ⟨1856,1861,21,.geometry,3446237205,292412⟩,
  ⟨1861,1920,21,.geometry,3508697926,281707⟩,
  ⟨1920,1925,21,.geometry,3532735779,268235⟩,
  ⟨1925,1985,21,.geometry,3477227207,249720⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 54684752243 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3535792820,240051⟩,
  ⟨1991,1992,21,.geometry,247030306,16255⟩,
  ⟨1992,2051,21,.off,3277806396,0⟩,
  ⟨2051,2058,21,.off,3570452051,0⟩,
  ⟨2058,2122,21,.off,3602719650,0⟩,
  ⟨2122,2180,21,.off,3555500639,0⟩,
  ⟨2180,2184,21,.off,3624142869,0⟩,
  ⟨2184,2244,21,.off,3635383416,0⟩,
  ⟨2244,2306,21,.off,3653953685,0⟩,
  ⟨2306,2369,21,.off,3720447269,0⟩,
  ⟨2369,2433,21,.off,3715427096,0⟩,
  ⟨2433,2497,21,.off,3743839555,0⟩,
  ⟨2497,2561,21,.off,3774125496,0⟩,
  ⟨2561,2625,21,.off,3798185949,0⟩,
  ⟨2625,2689,21,.off,3854589236,0⟩,
  ⟨2689,2754,21,.off,3895882611,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 55205535350 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3936518288,0⟩,
  ⟨2819,2884,21,.off,3983731967,0⟩,
  ⟨2884,3009,21,.off,3998950366,0⟩,
  ⟨3009,3076,21,.off,4066858093,0⟩,
  ⟨3076,3203,20,.off,4143527365,0⟩,
  ⟨3203,3328,20,.off,4149177070,0⟩,
  ⟨3328,3396,20,.off,4156832937,0⟩,
  ⟨3396,3530,20,.off,4212027487,0⟩,
  ⟨3530,3531,20,.off,4218831906,0⟩,
  ⟨3531,3532,20,.off,4285301632,0⟩,
  ⟨3532,3534,20,.off,4287801700,0⟩,
  ⟨3534,3535,20,.off,4353676888,0⟩,
  ⟨3535,3536,20,.off,4381749235,0⟩,
  ⟨3536,3538,20,.off,4445283529,0⟩,
  ⟨3538,3539,20,.off,4480342830,0⟩,
  ⟨3539,3540,20,.off,4250689332,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5632742 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5632742 67351300625 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 128902815157 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66682422681) (y := 62220392476) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216588740071 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87685924914) (y := 128902815157) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113546333421 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59337731454) (y := 54208601967) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 100801720899 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 50852502695) (y := 49949218204) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 214348054320 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113546333421) (y := 100801720899) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 430936794391 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216588740071) (y := 214348054320) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 97630372653 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 48995033431) (y := 48635339222) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 99152414599 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 48947472457) (y := 50204942142) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 196782787252 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 97630372653) (y := 99152414599) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1244660 (atoms : Atoms) : Ideal.Paid params 261220 1244660 106533140521 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1244660)
    (x := 51848388278) (y := 54684752243) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1244660_5632742 (atoms : Atoms) : Ideal.Paid params 1244660 5632742 122556835975 [] :=
  Ideal.Paid.append (o := params) (a := 1244660) (b := 2587549) (c := 5632742)
    (x := 55205535350) (y := 67351300625) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_5632742 (atoms : Atoms) : Ideal.Paid params 261220 5632742 229089976496 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1244660) (c := 5632742)
    (x := 106533140521) (y := 122556835975) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1244660 atoms) (M1244660_5632742 atoms)

private theorem M11515_5632742 (atoms : Atoms) : Ideal.Paid params 11515 5632742 425872763748 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 5632742)
    (x := 196782787252) (y := 229089976496) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_5632742 atoms)

private theorem M59_5632742 (atoms : Atoms) : Ideal.Paid params 59 5632742 856809558139 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 5632742)
    (x := 430936794391) (y := 425872763748) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_5632742 atoms)

private theorem budget : ticks 142439268637 ≤ params.sharpMainLo - ticks 856809558139 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 142439268637 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 856809558139) (amount := 142439268637)
    valid logRange (M59_5632742 atoms) budget

end Ideal.G650
