import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G676 and Blocks.VerifiedGroups.V676. -/
namespace Ideal.G676

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3534657445618593439,3577073334966016560,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,290848216924187334,97047814075971972,7856166567801100876871302⟩,
  ⟨1,5,563479237888434635,153722718621651142,7297762571560336353760352⟩,
  ⟨2,5,725249388159748432,173845493718768690,7162975400053944917147364⟩,
  ⟨2,6,1321621115426084224,273138016092757730,6740562032208021754190589⟩,
  ⟨2,7,2131449910886058698,400752070822579142,6401187189665143315575744⟩,
  ⟨2,8,3190399857560669269,559053936481577803,6149774105150786561244050⟩,
  ⟨2,9,4534489198801149411,749775989493175012,5969114908091141545496192⟩,
  ⟨2,10,6140309420990232821,971278188952591307,5812878071211910172936119⟩,
  ⟨2,11,8055427425750311059,1225728841339687063,5692308362253483417465557⟩,
  ⟨2,12,10272520050647121666,1512529061430215601,5591016365521598878789175⟩,
  ⟨2,13,12780942995963638203,1831160145444641714,5500737004060403686833014⟩,
  ⟨2,14,15605623647236744171,2182502232357796124,5423689940860951834237356⟩,
  ⟨3,13,21384061736066274542,2669280796538340448,5316884007070152394403911⟩,
  ⟨3,14,26352566710444776792,3218304349307473469,5221283593545828569789598⟩,
  ⟨3,15,31939935690170690797,3822918827127935111,5140336442450247565029006⟩,
  ⟨4,15,57290137356820866425,5962451663422719357,5068122547401874832145978⟩,
  ⟨5,15,101783293760549203793,9307843670563105520,5032922795736609349139641⟩,
  ⟨6,15,179632305966943637955,14527803126926935442,5016754314201648793181836⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8673361267,156499127⟩,
  ⟨35,66,17,.progression 14,8387417930,146872872⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7626868837,122708347⟩,
  ⟨70,72,17,.progression 14,7190859523,109857259⟩,
  ⟨72,75,17,.progression 14,6993169607,104307184⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6457024356,89974221⟩,
  ⟨79,80,17,.progression 14,6144141432,82146525⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5725269839,72174614⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 13,5250327969,61635467⟩,
  ⟨84,85,17,.progression 12,9986268108,112499593⟩,
  ⟨85,86,17,.progression 11,9429794014,101155360⟩,
  ⟨86,87,17,.progression 10,4505444552,46506527⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87576284530 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7891467160,72777279⟩,
  ⟨90,91,17,.progression 9,3714664727,32537695⟩,
  ⟨91,92,17,.progression 9,3660411167,31661973⟩,
  ⟨92,93,17,.progression 8,6785845551,55032958⟩,
  ⟨93,94,16,.progression 8,3241767705,25297374⟩,
  ⟨94,95,16,.progression 8,3122592255,23627257⟩,
  ⟨95,96,16,.progression 7,5988501845,43734290⟩,
  ⟨96,97,16,.progression 7,5654431190,39343397⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 7,10441820137,68084217⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2412187712,14732410⟩,
  ⟨129,130,16,.progression 6,6749348648,38955107⟩,
  ⟨130,131,16,.progression 5,6428077636,35628147⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66572527837 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2029066836,10744835⟩,
  ⟨132,133,16,.progression 5,3918841533,20168618⟩,
  ⟨133,134,16,.progression 5,5613512571,27838613⟩,
  ⟨134,135,16,.progression 5,3614174479,17434507⟩,
  ⟨135,136,16,.progression 5,1739285588,8144007⟩,
  ⟨136,137,16,.progression 4,6538434425,29117716⟩,
  ⟨137,138,16,.progression 4,1541402236,6545999⟩,
  ⟨138,139,16,.progression 4,4446596349,18308987⟩,
  ⟨139,140,16,.progression 4,4258639747,16960390⟩,
  ⟨140,141,16,.progression 4,4050536177,15537110⟩,
  ⟨141,142,16,.progression 3,3874828802,14344573⟩,
  ⟨142,143,16,.progression 3,3684575723,13096522⟩,
  ⟨143,144,16,.progression 3,4688383269,16061227⟩,
  ⟨144,145,16,.progression 3,5571893515,18362515⟩,
  ⟨145,146,16,.progression 2,3164403628,10003186⟩,
  ⟨146,147,16,.progression 2,3053168347,9366848⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62039778878 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,16,.progression 2,2912715416,8595808⟩,
  ⟨148,149,15,.progression 2,2771150522,7859895⟩,
  ⟨149,150,15,.progression 1,4430974898,12163628⟩,
  ⟨150,151,15,.progression 1,5058570662,13350938⟩,
  ⟨151,152,15,.progression 1,3997159482,10128519⟩,
  ⟨152,153,15,.progression 1,3834446683,9420302⟩,
  ⟨153,154,15,.progression 1,2919729611,6922506⟩,
  ⟨154,155,15,.progression 0,4165866086,9538869⟩,
  ⟨155,156,15,.progression 0,2667753623,5912966⟩,
  ⟨156,157,15,.progression 0,4419583990,9382157⟩,
  ⟨157,158,15,.progression 0,3020440188,6198755⟩,
  ⟨158,159,15,.progression 0,3477083500,6918265⟩,
  ⟨159,160,15,.progression 0,3307053316,6346615⟩,
  ⟨160,161,15,.progression 0,3676238211,6822990⟩,
  ⟨161,162,15,.progression 0,4501621144,8088958⟩,
  ⟨162,163,15,.progression 21,3807849358,6597170⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59102485031 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2732351950,4570831⟩,
  ⟨192,193,15,.progression 21,3468045203,5585523⟩,
  ⟨193,194,15,.progression 21,3313633283,5158277⟩,
  ⟨194,195,15,.progression 21,3586570883,5428483⟩,
  ⟨195,196,15,.progression 21,2263921768,3298758⟩,
  ⟨196,197,15,.progression 21,5023205960,7078582⟩,
  ⟨197,198,15,.progression 21,3077738474,4207388⟩,
  ⟨198,199,15,.progression 21,4248303525,5652034⟩,
  ⟨199,200,15,.progression 21,3104297353,4012713⟩,
  ⟨200,201,14,.progression 21,2972916588,3757910⟩,
  ⟨201,202,14,.progression 21,3114758806,3849948⟩,
  ⟨202,256,14,.progression 21,2974299070,3606258⟩,
  ⟨256,257,14,.progression 20,3869476466,4588096⟩,
  ⟨257,258,14,.progression 20,2717128069,3133953⟩,
  ⟨258,260,14,.progression 20,3519394962,3935458⟩,
  ⟨260,261,14,.progression 20,3803066694,4139683⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53861112949 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2775790936,2948119⟩,
  ⟨262,264,14,.progression 20,2847798556,2954011⟩,
  ⟨264,265,14,.progression 20,4471807365,4546239⟩,
  ⟨265,266,14,.progression 20,2775865578,2766830⟩,
  ⟨266,267,14,.progression 20,3178521637,3116198⟩,
  ⟨267,269,14,.progression 20,2524910272,2439574⟩,
  ⟨269,270,14,.progression 20,3385187647,3234751⟩,
  ⟨270,271,14,.progression 20,3375276546,3192704⟩,
  ⟨271,273,14,.progression 20,3231566924,3036446⟩,
  ⟨273,274,14,.progression 20,3357930587,3139795⟩,
  ⟨274,275,14,.progression 19,3071910607,2844950⟩,
  ⟨275,277,14,.progression 19,3065111523,2790204⟩,
  ⟨277,278,14,.progression 19,3045513047,2728579⟩,
  ⟨278,279,14,.progression 19,3026421889,2676227⟩,
  ⟨279,281,14,.progression 19,3328199393,2909910⟩,
  ⟨281,282,14,.progression 19,2761541950,2395235⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50271074229 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3243900964,2796427⟩,
  ⟨283,284,14,.progression 19,3006981816,2583337⟩,
  ⟨284,286,14,.progression 19,3066230453,2631359⟩,
  ⟨286,287,14,.progression 19,3369266542,2895346⟩,
  ⟨287,288,14,.progression 19,2878128015,2483097⟩,
  ⟨288,290,14,.progression 19,3241692440,2813849⟩,
  ⟨290,291,14,.progression 19,2560768167,2241406⟩,
  ⟨291,320,13,.progression 19,3413867679,3021853⟩,
  ⟨320,322,13,.progression 19,2835175086,2545451⟩,
  ⟨322,323,13,.progression 19,2852166975,2600249⟩,
  ⟨323,325,13,.progression 19,3377144182,3135062⟩,
  ⟨325,326,13,.progression 19,3284332365,3114480⟩,
  ⟨326,327,12,.progression 19,3083915462,2989717⟩,
  ⟨327,328,12,.progression 19,2894553462,2874908⟩,
  ⟨328,330,11,.progression 19,2932371120,2990141⟩,
  ⟨330,331,11,.progression 19,2956420743,3104088⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49041736241 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2873661087,3111635⟩,
  ⟨332,334,11,.progression 19,3270964093,3654154⟩,
  ⟨334,335,10,.progression 19,3036631161,3507193⟩,
  ⟨335,336,10,.progression 19,2945378001,3522830⟩,
  ⟨336,340,10,.progression 19,2855466732,3541994⟩,
  ⟨340,341,10,.progression 19,3247255539,4176864⟩,
  ⟨341,345,10,.progression 19,3105376695,4148525⟩,
  ⟨345,349,9,.progression 19,2785711580,3872662⟩,
  ⟨349,352,9,.progression 19,3011436973,4354760⟩,
  ⟨352,384,9,.progression 19,3047101437,4586800⟩,
  ⟨384,389,9,.progression 19,2781264831,4372469⟩,
  ⟨389,394,8,.progression 19,3058558208,5006225⟩,
  ⟨394,398,8,.progression 19,3092373972,5293279⟩,
  ⟨398,402,8,.progression 19,3094608309,5533509⟩,
  ⟨402,407,8,.progression 19,3036067412,5677426⟩,
  ⟨407,411,8,.progression 19,2806520494,5478570⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48118215419 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,8,.progression 19,2996721513,6121329⟩,
  ⟨418,452,7,.progression 19,2846609875,6075408⟩,
  ⟨452,458,7,.progression 19,3139515708,7020618⟩,
  ⟨458,463,7,.progression 19,2831780464,6633630⟩,
  ⟨463,470,7,.progression 19,2890852024,7090268⟩,
  ⟨470,475,7,.progression 19,3246088546,8345488⟩,
  ⟨475,482,7,.progression 18,2920364729,7850502⟩,
  ⟨482,516,7,.progression 18,2969645161,8348559⟩,
  ⟨516,522,7,.progression 18,2894744836,8502208⟩,
  ⟨522,528,6,.progression 18,2917372547,8957754⟩,
  ⟨528,533,6,.progression 18,3205937513,10314427⟩,
  ⟨533,540,6,.geometry,2814451578,8712888⟩,
  ⟨540,546,6,.geometry,2878012601,8452062⟩,
  ⟨546,581,6,.geometry,3011457338,8382771⟩,
  ⟨581,589,6,.geometry,3012129955,7946446⟩,
  ⟨589,596,5,.geometry,2944155010,7360308⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47645954064 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3052389540,7238151⟩,
  ⟨604,611,5,.geometry,3000961095,6755503⟩,
  ⟨611,647,5,.geometry,2879557247,6142097⟩,
  ⟨647,654,5,.geometry,2932787827,5933312⟩,
  ⟨654,662,5,.geometry,2887813384,5541573⟩,
  ⟨662,674,5,.geometry,3068469064,5578486⟩,
  ⟨674,716,5,.geometry,2955283543,5088703⟩,
  ⟨716,728,5,.geometry,3030186620,4940466⟩,
  ⟨728,769,5,.geometry,2978788668,4600813⟩,
  ⟨769,782,5,.geometry,2941165888,4298422⟩,
  ⟨782,795,4,.geometry,3067709257,4250002⟩,
  ⟨795,837,4,.geometry,2972901943,3906037⟩,
  ⟨837,852,4,.geometry,2985557303,3717723⟩,
  ⟨852,866,4,.geometry,2991506662,3528509⟩,
  ⟨866,910,4,.geometry,2980012350,3329639⟩,
  ⟨910,924,4,.geometry,2971133472,3144107⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 47774217406 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3071206431,3077994⟩,
  ⟨968,981,4,.geometry,3015756521,2860117⟩,
  ⟨981,1024,4,.geometry,3063543643,2748787⟩,
  ⟨1024,1037,4,.geometry,2969696025,2522206⟩,
  ⟨1037,1051,3,.geometry,3123031637,2509979⟩,
  ⟨1051,1097,3,.geometry,2993976645,2280932⟩,
  ⟨1097,1155,3,.geometry,2976069652,2148871⟩,
  ⟨1155,1182,3,.geometry,3079767926,2105416⟩,
  ⟨1182,1238,3,.geometry,3054345738,1977696⟩,
  ⟨1238,1291,3,.geometry,3079381549,1888754⟩,
  ⟨1291,1345,3,.geometry,3031140819,1759618⟩,
  ⟨1345,1372,3,.geometry,3129837651,1719260⟩,
  ⟨1372,1377,3,.geometry,3066571064,1592667⟩,
  ⟨1377,1410,3,.geometry,3054615027,1501587⟩,
  ⟨1410,1415,2,.geometry,3128440827,1456929⟩,
  ⟨1415,1420,2,.geometry,3050457685,1347216⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 48921336869 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3132944248,1311140⟩,
  ⟨1425,1429,2,.geometry,3062265177,1214514⟩,
  ⟨1429,1433,2,.geometry,3057190903,1148429⟩,
  ⟨1433,1439,2,.geometry,3159948343,1124080⟩,
  ⟨1439,1443,1,.geometry,3172079109,1068536⟩,
  ⟨1443,1476,1,.geometry,3131861116,999032⟩,
  ⟨1476,1480,1,.geometry,3123172289,943593⟩,
  ⟨1480,1485,1,.geometry,3089914073,883667⟩,
  ⟨1485,1490,1,.geometry,3115801294,844028⟩,
  ⟨1490,1495,1,.geometry,3178748498,814470⟩,
  ⟨1495,1499,1,.geometry,3183043071,771598⟩,
  ⟨1499,1539,1,.geometry,3126438877,716614⟩,
  ⟨1539,1544,1,.geometry,3197636918,693238⟩,
  ⟨1544,1549,1,.geometry,3208307775,657296⟩,
  ⟨1549,1554,1,.geometry,3216172809,622597⟩,
  ⟨1554,1600,0,.geometry,3197336127,585069⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50367258528 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3248152186,563165⟩,
  ⟨1605,1610,0,.geometry,3219200415,528715⟩,
  ⟨1610,1615,0,.geometry,3220874237,500698⟩,
  ⟨1615,1666,0,.geometry,3252897153,478694⟩,
  ⟨1666,1671,0,.geometry,3271067841,455524⟩,
  ⟨1671,1676,0,.geometry,3247580498,427796⟩,
  ⟨1676,1729,0,.geometry,3298891012,411031⟩,
  ⟨1729,1734,0,.geometry,3288833715,387424⟩,
  ⟨1734,1739,0,.geometry,3311439868,368650⟩,
  ⟨1739,1795,0,.geometry,3313983126,348597⟩,
  ⟨1795,1800,0,.geometry,3322787709,330100⟩,
  ⟨1800,1856,0,.geometry,3344608874,313644⟩,
  ⟨1856,1861,0,.geometry,3339104572,295605⟩,
  ⟨1861,1920,0,.geometry,3409635195,284783⟩,
  ⟨1920,1925,21,.geometry,3432536366,271164⟩,
  ⟨1925,1985,21,.geometry,3374113975,252446⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 52901924778 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3426191953,242672⟩,
  ⟨1991,2051,21,.geometry,3410872296,228604⟩,
  ⟨2051,2058,21,.geometry,3449626510,218735⟩,
  ⟨2058,2122,21,.geometry,3475398772,208401⟩,
  ⟨2122,2126,21,.geometry,754067182,43663⟩,
  ⟨2126,2180,21,.off,2669677532,0⟩,
  ⟨2180,2184,21,.off,3484650692,0⟩,
  ⟨2184,2244,21,.off,3489439956,0⟩,
  ⟨2244,2306,21,.off,3501018553,0⟩,
  ⟨2306,2369,21,.off,3558180247,0⟩,
  ⟨2369,2433,21,.off,3546615996,0⟩,
  ⟨2433,2497,21,.off,3566745428,0⟩,
  ⟨2497,2561,21,.off,3588345212,0⟩,
  ⟨2561,2625,21,.off,3603723298,0⟩,
  ⟨2625,2689,21,.off,3649391836,0⟩,
  ⟨2689,2754,21,.off,3680354905,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 52855242443 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3710347427,0⟩,
  ⟨2819,2884,21,.off,3746133516,0⟩,
  ⟨2884,3009,21,.off,3751526454,0⟩,
  ⟨3009,3076,21,.off,3805961330,0⟩,
  ⟨3076,3203,21,.off,3868376160,0⟩,
  ⟨3203,3328,21,.off,3891505833,0⟩,
  ⟨3328,3396,21,.off,3917191766,0⟩,
  ⟨3396,3530,21,.off,3988415400,0⟩,
  ⟨3530,3531,21,.off,4014702138,0⟩,
  ⟨3531,3532,20,.off,4086920181,0⟩,
  ⟨3532,3534,20,.off,4081152467,0⟩,
  ⟨3534,3535,20,.off,4135381728,0⟩,
  ⟨3535,3536,20,.off,4153253907,0⟩,
  ⟨3536,3538,20,.off,4204347324,0⟩,
  ⟨3538,3539,20,.off,4228035393,0⟩,
  ⟨3539,3541,20,.off,4241088258,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 63824339282 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4305848967,0⟩,
  ⟨3542,3543,20,.off,4326870695,0⟩,
  ⟨3543,3544,20,.off,1272579651,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 9905299313 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154148812367 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87576284530) (y := 66572527837) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121142263909 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62039778878) (y := 59102485031) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275291076276 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154148812367) (y := 121142263909) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104132187178 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53861112949) (y := 50271074229) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 97159951660 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 49041736241) (y := 48118215419) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 201292138838 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104132187178) (y := 97159951660) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 476583215114 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275291076276) (y := 201292138838) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95420171470 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47645954064) (y := 47774217406) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 99288595397 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 48921336869) (y := 50367258528) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 194708766867 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95420171470) (y := 99288595397) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 105757167221 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 52901924778) (y := 52855242443) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 73729638595 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 63824339282) (y := 9905299313) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 179486805816 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 105757167221) (y := 73729638595) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 374195572683 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 194708766867) (y := 179486805816) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 850778787797 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 476583215114) (y := 374195572683) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 148628318654 ≤ params.sharpMainLo - ticks 850778787797 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 148628318654 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 850778787797) (amount := 148628318654)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G676
