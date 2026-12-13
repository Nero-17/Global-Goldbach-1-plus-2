import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G416 and Blocks.VerifiedGroups.V416. -/
namespace Ideal.G416

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨5508010936866553,5541059002487752,29,378477⟩
def heads : Array DesignQuote := #[
  ⟨1,4,6097499739919230086,2034561153036375835,6501587493214522830167528⟩,
  ⟨1,5,11813083796161398784,3222723506187540201,6039464852765451354493855⟩,
  ⟨2,5,15204519208156020301,3644587892250200807,5927918008519123756917452⟩,
  ⟨2,6,27707177316444162998,5726208284554642422,5578338166282864946655687⟩,
  ⟨2,7,44684865378348734855,8401576099964679937,5297479147734075817043670⟩,
  ⟨2,8,66885264915760741848,11720299240610092560,5089415310008377100135736⟩,
  ⟨3,8,100912680564647069390,15283431058700611056,5021796071768686358152529⟩,
  ⟨4,8,149330283532622906308,19713452116985195797,5005687270871371056419194⟩,
  ⟨5,8,202599682108898943262,24005218328763341852,5000933854213146869022472⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17888532599,638648028⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16698008065,560391018⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13920170204,397123413⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12531286972,325615465⟩,
  ⟨22,24,8,.progression 5,11936059860,297206635⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10900897293,251019059⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86344958611 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9646788376,200572805⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8652179519,164890802⟩,
  ⟨35,66,8,.progression 5,8367172084,155414782⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 4,7609115162,131360544⟩,
  ⟨70,72,7,.progression 4,7174198208,118169257⟩,
  ⟨72,75,7,.progression 4,6976959949,112475159⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6442040465,97776062⟩,
  ⟨79,80,7,.progression 4,6129874656,89754135⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5711965554,79108069⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67859815588 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5238117945,67888301⟩,
  ⟨84,85,7,.progression 3,9963037068,124472485⟩,
  ⟨85,86,7,.progression 2,9407851745,112536605⟩,
  ⟨86,87,7,.progression 2,4494959863,51834446⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7873109995,81834846⟩,
  ⟨90,91,7,.progression 1,3706027955,36776941⟩,
  ⟨91,92,7,.progression 1,3651902371,35835806⟩,
  ⟨92,93,7,.progression 1,6770088744,62882413⟩,
  ⟨93,94,7,.progression 1,3234287957,29104528⟩,
  ⟨94,95,7,.progression 0,3115797768,27320541⟩,
  ⟨95,96,7,.progression 0,5976392340,50704126⟩,
  ⟨96,97,7,.progression 0,5644251400,45814917⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10426495990,79832516⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80309159612 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2409514327,17463101⟩,
  ⟨129,130,6,.progression 0,6743944411,46731082⟩,
  ⟨130,131,6,.progression 12,6423473153,42979972⟩,
  ⟨131,132,6,.progression 12,2027816524,13013679⟩,
  ⟨132,133,6,.progression 12,3916691990,24494774⟩,
  ⟨133,134,6,.progression 12,5610958395,33942397⟩,
  ⟨134,135,6,.progression 12,3612797885,21324742⟩,
  ⟨135,136,6,.progression 12,1738770644,9998202⟩,
  ⟨136,137,6,.progression 12,6537452328,36118371⟩,
  ⟨137,138,6,.progression 12,1541398649,8216930⟩,
  ⟨138,139,6,.progression 12,4447050431,23179945⟩,
  ⟨139,140,6,.progression 12,4259588915,21689014⟩,
  ⟨140,141,6,.progression 12,4052037529,20117582⟩,
  ⟨141,142,6,.progression 12,3876800297,18855045⟩,
  ⟨142,143,6,.progression 12,3687060439,17555302⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61241036055 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 12,4692307091,21951519⟩,
  ⟨144,145,6,.progression 11,5577591200,25278438⟩,
  ⟨145,146,6,.progression 11,3168318372,13894842⟩,
  ⟨146,147,6,.progression 11,3057395318,13141640⟩,
  ⟨147,148,6,.progression 11,2917339755,12230135⟩,
  ⟨148,149,6,.progression 11,2776809011,11361636⟩,
  ⟨149,150,6,.progression 11,4442318838,17841803⟩,
  ⟨150,151,6,.progression 11,5074832848,19974401⟩,
  ⟨151,152,6,.progression 11,4012960881,15498560⟩,
  ⟨152,153,6,.progression 11,3851934274,14686263⟩,
  ⟨153,154,6,.progression 11,2935259952,11047011⟩,
  ⟨154,155,6,.progression 11,4191402519,15609375⟩,
  ⟨155,156,6,.progression 11,2685932878,9937551⟩,
  ⟨156,157,6,.progression 11,4454040905,16381160⟩,
  ⟨157,158,6,.progression 11,3046511007,11177797⟩,
  ⟨158,159,6,.progression 10,3509955412,12698219⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60637620611 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3341768163,11884177⟩,
  ⟨160,161,6,.progression 10,3718727470,13039218⟩,
  ⟨161,162,6,.progression 10,4558728518,15796982⟩,
  ⟨162,163,6,.progression 10,3860762889,13253565⟩,
  ⟨163,192,6,.progression 10,2773421932,9462925⟩,
  ⟨192,193,5,.progression 10,3522582659,11976088⟩,
  ⟨193,194,5,.progression 10,3367737152,11440662⟩,
  ⟨194,195,5,.progression 10,3647049619,12403671⟩,
  ⟨195,196,5,.progression 10,2303900818,7872427⟩,
  ⟨196,197,5,.progression 10,5115818587,17608827⟩,
  ⟨197,198,5,.progression 10,3136895292,10901756⟩,
  ⟨198,199,5,.progression 10,4333274080,15233256⟩,
  ⟨199,200,5,.progression 10,3169277471,11317375⟩,
  ⟨200,201,5,.progression 10,3038027432,11016211⟩,
  ⟨201,202,5,.progression 10,3188356625,11786504⟩,
  ⟨202,256,5,.progression 10,3049702002,11505953⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56322530306 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3974720545,15341210⟩,
  ⟨257,258,5,.progression 10,2795890423,11039125⟩,
  ⟨258,260,5,.progression 10,3629269419,14750558⟩,
  ⟨260,261,5,.progression 10,3930092749,16437540⟩,
  ⟨261,262,5,.progression 10,2874737323,12385221⟩,
  ⟨262,264,5,.progression 10,2956315598,13156319⟩,
  ⟨264,265,5,.progression 10,4652988090,21370699⟩,
  ⟨265,266,5,.progression 10,2896029326,13786823⟩,
  ⟨266,267,5,.progression 10,3324925308,16396685⟩,
  ⟨267,269,5,.progression 10,2648734222,13556573⟩,
  ⟨269,270,5,.progression 10,3560777032,18863780⟩,
  ⟨270,271,5,.progression 10,3561825483,19646350⟩,
  ⟨271,273,5,.progression 10,3420335972,19562700⟩,
  ⟨273,274,5,.progression 10,3566492594,21259109⟩,
  ⟨274,275,5,.progression 10,3274123385,20315502⟩,
  ⟨275,277,4,.progression 10,3276477078,21155803⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 54612758544 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3261740110,22005455⟩,
  ⟨278,279,4,.progression 10,3247550988,22867953⟩,
  ⟨279,281,4,.progression 10,3579025101,26380394⟩,
  ⟨281,282,4,.progression 10,2975707021,22869785⟩,
  ⟨282,283,4,.progression 10,3503466812,28169660⟩,
  ⟨283,284,4,.progression 10,3254948547,27320994⟩,
  ⟨284,286,4,.progression 10,3326759262,29126811⟩,
  ⟨286,287,4,.progression 10,3665191258,33606408⟩,
  ⟨287,288,4,.progression 10,3139495170,30138083⟩,
  ⟨288,290,4,.progression 9,3545620202,35450987⟩,
  ⟨290,291,3,.progression 9,2802282459,29253738⟩,
  ⟨291,320,3,.progression 9,3739301083,40806286⟩,
  ⟨320,322,3,.progression 9,3109495805,35524746⟩,
  ⟨322,323,3,.progression 9,3132121358,37354976⟩,
  ⟨323,325,3,.geometry,3713798446,41984884⟩,
  ⟨325,326,3,.geometry,3617300168,38587987⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 54115252937 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3402658182,34371710⟩,
  ⟨327,328,3,.geometry,3201487434,30627009⟩,
  ⟨328,330,3,.geometry,3253340997,29471596⟩,
  ⟨330,331,2,.geometry,3287657726,28179830⟩,
  ⟨331,332,2,.geometry,3198555149,25970841⟩,
  ⟨332,334,2,.geometry,3644161432,28070906⟩,
  ⟨334,335,2,.geometry,3388108373,24740858⟩,
  ⟨335,336,2,.geometry,3292050329,22772809⟩,
  ⟨336,340,2,.geometry,3197460293,20936423⟩,
  ⟨340,341,1,.geometry,3642696354,22610759⟩,
  ⟨341,345,1,.geometry,3487406962,20510947⟩,
  ⟨345,349,1,.geometry,3133552003,17441675⟩,
  ⟨349,352,1,.geometry,3394199280,17911319⟩,
  ⟨352,384,1,.geometry,3441540345,17211573⟩,
  ⟨384,389,1,.geometry,3148572012,14865736⟩,
  ⟨389,394,1,.geometry,3470492837,15541018⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 53955174717 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3520797498,14886653⟩,
  ⟨398,402,1,.geometry,3535422921,14137530⟩,
  ⟨402,407,1,.geometry,3481158324,13148373⟩,
  ⟨407,411,1,.geometry,3229577729,11548613⟩,
  ⟨411,418,1,.geometry,3462060743,11684580⟩,
  ⟨418,452,0,.geometry,3293403211,10540575⟩,
  ⟨452,458,0,.geometry,3638597068,11023443⟩,
  ⟨458,463,0,.geometry,3287863626,9430325⟩,
  ⟨463,470,0,.geometry,3362688282,9135746⟩,
  ⟨470,475,0,.geometry,3783412228,9720756⟩,
  ⟨475,482,0,.geometry,3410737452,8291599⟩,
  ⟨482,516,0,.geometry,3475780244,7987714⟩,
  ⟨516,522,0,.geometry,3395540396,7385248⟩,
  ⟨522,528,0,.geometry,3430724295,7057393⟩,
  ⟨528,533,0,.geometry,3784247253,7349752⟩,
  ⟨533,540,0,.geometry,3334961618,6118550⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 55586419738 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3423822564,5935388⟩,
  ⟨546,581,0,.geometry,3597548841,5886729⟩,
  ⟨581,589,0,.geometry,3613959160,5580324⟩,
  ⟨589,596,12,.geometry,3546050662,5168714⟩,
  ⟨596,604,12,.geometry,3682487232,5082931⟩,
  ⟨604,611,12,.geometry,3626573453,4743996⟩,
  ⟨611,647,12,.geometry,3486215240,4313237⟩,
  ⟨647,654,12,.geometry,3557280244,4166621⟩,
  ⟨654,662,12,.geometry,3509507571,3891526⟩,
  ⟨662,674,12,.geometry,3736718472,3917448⟩,
  ⟨674,716,12,.geometry,3606599518,3573502⟩,
  ⟨716,728,12,.geometry,3706277949,3469405⟩,
  ⟨728,769,12,.geometry,3651779623,3230887⟩,
  ⟨769,782,12,.geometry,3614415121,3018536⟩,
  ⟨782,795,12,.geometry,3785206695,2984534⟩,
  ⟨795,837,12,.geometry,3684833272,2742988⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 57896982383 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3718076151,2610746⟩,
  ⟨852,866,12,.geometry,3743963821,2477873⟩,
  ⟨866,910,12,.geometry,3748675909,2338219⟩,
  ⟨910,924,12,.geometry,3757338114,2207931⟩,
  ⟨924,968,12,.geometry,3905162683,2161505⟩,
  ⟨968,981,12,.geometry,3856630122,2008503⟩,
  ⟨981,1024,12,.geometry,3940960426,1930323⟩,
  ⟨1024,1037,12,.geometry,3843309885,1771209⟩,
  ⟨1037,1051,12,.geometry,4071755998,1762624⟩,
  ⟨1051,1097,12,.geometry,3938440331,1601778⟩,
  ⟨1097,1155,12,.geometry,3951065071,1509040⟩,
  ⟨1155,1182,12,.geometry,4128361037,1478525⟩,
  ⟨1182,1183,12,.geometry,74833764,25923⟩,
  ⟨1183,1238,12,.off,4059875535,0⟩,
  ⟨1238,1291,11,.off,4210684609,0⟩,
  ⟨1291,1345,11,.off,4158179668,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 59131197323 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4308034918,0⟩,
  ⟨1372,1377,11,.off,4235847512,0⟩,
  ⟨1377,1410,11,.off,4234390215,0⟩,
  ⟨1410,1415,11,.off,4364987121,0⟩,
  ⟨1415,1420,11,.off,4285047232,0⟩,
  ⟨1420,1425,11,.off,4432183282,0⟩,
  ⟨1425,1429,11,.off,4363884250,0⟩,
  ⟨1429,1433,11,.off,4389836185,0⟩,
  ⟨1433,1439,11,.off,4573099407,0⟩,
  ⟨1439,1443,11,.off,4628401250,0⟩,
  ⟨1443,1476,11,.off,4612403700,0⟩,
  ⟨1476,1480,11,.off,4643622831,0⟩,
  ⟨1480,1483,11,.off,2745720776,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 378477 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 378477 55817458679 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148168975200 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67859815588) (y := 80309159612) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234513933811 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86344958611) (y := 148168975200) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 116960150917 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60637620611) (y := 56322530306) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178201186972 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61241036055) (y := 116960150917) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 412715120783 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234513933811) (y := 178201186972) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 108070427654 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 54115252937) (y := 53955174717) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 162683186198 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 54612758544) (y := 108070427654) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 113483402121 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 55586419738) (y := 57896982383) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_378477 (atoms : Atoms) : Ideal.Paid params 98458 378477 114948656002 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 378477)
    (x := 59131197323) (y := 55817458679) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_378477 (atoms : Atoms) : Ideal.Paid params 20670 378477 228432058123 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 378477)
    (x := 113483402121) (y := 114948656002) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_378477 atoms)

private theorem M1996_378477 (atoms : Atoms) : Ideal.Paid params 1996 378477 391115244321 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 378477)
    (x := 162683186198) (y := 228432058123) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_378477 atoms)

private theorem M29_378477 (atoms : Atoms) : Ideal.Paid params 29 378477 803830365104 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 378477)
    (x := 412715120783) (y := 391115244321) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_378477 atoms)

private theorem budget : ticks 196117849846 ≤ params.sharpMainLo - ticks 803830365104 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 196117849846 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 803830365104) (amount := 196117849846)
    valid logRange (M29_378477 atoms) budget

end Ideal.G416
