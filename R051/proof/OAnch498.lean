import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G498 and Blocks.VerifiedGroups.V498. -/
namespace Ideal.G498

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨8956282981810085,9010020679700945,29,470096⟩
def heads : Array DesignQuote := #[
  ⟨1,4,4781731598811345367,1595527293740182977,6501587451863670767369500⟩,
  ⟨1,5,9263960475882195028,2527298482341733402,6039464814353752992237845⟩,
  ⟨2,5,11923564635196385268,2858129600991272654,5927917970816876287895721⟩,
  ⟨2,6,21728297746071825955,4490561315403595689,5578338130803985901966386⟩,
  ⟨2,7,35042402372999515439,6588616890636749682,5297479114041492771390682⟩,
  ⟨2,8,52452219172978665680,9191199439391539915,5089415277639104243323961⟩,
  ⟨3,8,79136924515200665195,11985450208641266033,5021796039829479715164186⟩,
  ⟨4,8,117106586934800659989,15459525932434687189,5005687239034618259281445⟩,
  ⟨5,8,158881085851871337267,18825180544990593923,5000933822406626354266866⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17882478649,634289055⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16691916575,555986145⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13913979745,393460885⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12525039324,322317086⟩,
  ⟨22,24,8,.progression 5,11929785856,293883348⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10894574212,247649323⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86285360203 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9640399287,197140465⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8645731767,161402704⟩,
  ⟨35,66,8,.progression 5,8360705632,151909158⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 5,7602597715,128087956⟩,
  ⟨70,72,8,.progression 5,7167989407,115427987⟩,
  ⟨72,75,8,.progression 5,6970935855,109963966⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,8,.progression 4,6436517166,95237517⟩,
  ⟨79,80,8,.progression 4,6124643311,87197278⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 4,5706854672,77025510⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67779767353 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5232969129,66165564⟩,
  ⟨84,85,7,.progression 3,9952695203,121001742⟩,
  ⟨85,86,7,.progression 3,9397460004,109362002⟩,
  ⟨86,87,7,.progression 3,4489744109,50518377⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 2,7862562112,79798344⟩,
  ⟨90,91,7,.progression 2,3700727870,35831450⟩,
  ⟨91,92,7,.progression 1,3646595525,34896968⟩,
  ⟨92,93,7,.progression 1,6759409330,60983401⟩,
  ⟨93,94,7,.progression 1,3228928342,28148596⟩,
  ⟨94,95,7,.progression 1,3110421739,26385950⟩,
  ⟨95,96,7,.progression 1,5965603491,49125648⟩,
  ⟨96,97,7,.progression 1,5633412959,44598690⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10404679380,77458865⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80169484790 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2404025703,16862664⟩,
  ⟨129,130,7,.progression 0,6727631168,44911198⟩,
  ⟨130,131,7,.progression 0,6408191272,41379400⟩,
  ⟨131,132,7,.progression 0,2023087388,12608279⟩,
  ⟨132,133,7,.progression 12,3907681031,23811019⟩,
  ⟨133,134,7,.progression 12,5598292252,32909493⟩,
  ⟨134,135,6,.progression 12,3604734126,20632475⟩,
  ⟨135,136,6,.progression 12,1734725863,9650060⟩,
  ⟨136,137,6,.progression 12,6521189602,34712728⟩,
  ⟨137,138,6,.progression 12,1537313234,7862434⟩,
  ⟨138,139,6,.progression 12,4434754487,22110268⟩,
  ⟨139,140,6,.progression 12,4247249216,20612508⟩,
  ⟨140,141,6,.progression 12,4039647169,19033158⟩,
  ⟨141,142,6,.progression 12,3864365006,17763604⟩,
  ⟨142,143,6,.progression 12,3674574212,16455897⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61068776914 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 12,4675595648,20475776⟩,
  ⟨144,145,6,.progression 12,5556616696,23804778⟩,
  ⟨145,146,6,.progression 12,3155678123,13234135⟩,
  ⟨146,147,6,.progression 11,3044718599,12509532⟩,
  ⟨147,148,6,.progression 11,2904615264,11593542⟩,
  ⟨148,149,6,.progression 11,2764034156,10720312⟩,
  ⟨149,150,6,.progression 11,4420957682,16766387⟩,
  ⟨150,151,6,.progression 11,5049098975,18674462⟩,
  ⟨151,152,6,.progression 11,3991426639,14406879⟩,
  ⟨152,153,6,.progression 11,3830330075,13588013⟩,
  ⟨153,154,6,.progression 11,2917910106,10162163⟩,
  ⟨154,155,6,.progression 11,4165276695,14272603⟩,
  ⟨155,156,6,.progression 11,2668461441,9041276⟩,
  ⟨156,157,6,.progression 11,4423336685,14800527⟩,
  ⟨157,158,6,.progression 11,3024504887,10041767⟩,
  ⟨158,159,6,.progression 11,3483463936,11503621⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60301621380 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 11,3315175123,10905673⟩,
  ⟨160,161,6,.progression 10,3687587908,12016590⟩,
  ⟨161,162,6,.progression 10,4518543521,14472867⟩,
  ⟨162,163,6,.progression 10,3824908572,12068148⟩,
  ⟨163,192,6,.progression 10,2746441273,8568223⟩,
  ⟨192,193,6,.progression 10,3488677740,10774766⟩,
  ⟨193,194,6,.progression 10,3335905345,10231576⟩,
  ⟨194,195,6,.progression 10,3613135974,11036039⟩,
  ⟨195,196,6,.progression 10,2282999504,6953667⟩,
  ⟨196,197,5,.progression 10,5069842900,15449979⟩,
  ⟨197,198,5,.progression 10,3107226344,9504664⟩,
  ⟨198,199,5,.progression 10,4290264167,13202568⟩,
  ⟨199,200,5,.progression 10,3136058101,9744269⟩,
  ⟨200,201,5,.progression 10,3004694645,9433822⟩,
  ⟨201,202,5,.progression 10,3151551606,10034500⟩,
  ⟨202,256,5,.progression 10,3012765133,9743154⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 55759918361 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3924168659,12922374⟩,
  ⟨257,258,5,.progression 10,2758694809,9255141⟩,
  ⟨258,260,5,.progression 10,3578347056,12301384⟩,
  ⟨260,261,5,.progression 10,3872169344,13644496⟩,
  ⟨261,262,5,.progression 10,2830284592,10236395⟩,
  ⟨262,264,5,.progression 10,2908265735,10827644⟩,
  ⟨264,265,5,.progression 10,4573776550,17522702⟩,
  ⟨265,266,5,.progression 10,2844175119,11261326⟩,
  ⟨266,267,5,.progression 10,3262478335,13347908⟩,
  ⟨267,269,5,.progression 10,2596505782,11000417⟩,
  ⟨269,270,5,.progression 10,3487417213,15265502⟩,
  ⟨270,271,5,.progression 10,3484684507,15853143⟩,
  ⟨271,273,5,.progression 10,3342941140,15748695⟩,
  ⟨273,274,5,.progression 10,3481751537,17072948⟩,
  ⟨274,275,5,.progression 10,3192628433,16280431⟩,
  ⟨275,277,5,.progression 10,3193081949,16921774⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 53550833040 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,5,.progression 10,3180950969,17569089⟩,
  ⟨278,279,5,.progression 10,3169352596,18228088⟩,
  ⟨279,281,5,.progression 10,3495572300,20994883⟩,
  ⟨281,282,5,.progression 10,2908470004,18177266⟩,
  ⟨282,283,4,.progression 10,3422738392,22361080⟩,
  ⟨283,284,4,.progression 10,3176476312,21663455⟩,
  ⟨284,286,4,.progression 10,3242946534,23072512⟩,
  ⟨286,287,4,.progression 10,3568330052,26594820⟩,
  ⟨287,288,4,.progression 10,3052519185,23829030⟩,
  ⟨288,290,4,.progression 10,3442950316,28081460⟩,
  ⟨290,291,4,.progression 10,2723748712,23213470⟩,
  ⟨291,320,4,.progression 9,3638491009,32395336⟩,
  ⟨320,322,4,.progression 9,3029218219,28169372⟩,
  ⟨322,323,4,.progression 9,3054744814,29591081⟩,
  ⟨323,325,3,.progression 9,3624357675,36669672⟩,
  ⟨325,326,3,.progression 9,3525800453,37426872⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 52664705028 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3312574084,34832659⟩,
  ⟨327,328,3,.geometry,3112833183,31037739⟩,
  ⟨328,330,3,.geometry,3159152547,29866831⟩,
  ⟨330,331,3,.geometry,3192475169,28557742⟩,
  ⟨331,332,3,.geometry,3110663507,26319128⟩,
  ⟨332,334,3,.geometry,3549447374,28447357⟩,
  ⟨334,335,3,.geometry,3305354969,25072650⟩,
  ⟨335,336,3,.geometry,3217061295,23078209⟩,
  ⟨336,340,2,.geometry,3122884125,21217195⟩,
  ⟨340,341,2,.geometry,3554049650,22913985⟩,
  ⟨341,345,2,.geometry,3401506421,20786013⟩,
  ⟨345,349,2,.geometry,3055380816,17675580⟩,
  ⟨349,352,2,.geometry,3308451398,18151522⟩,
  ⟨352,384,2,.geometry,3353458508,17442392⟩,
  ⟨384,389,1,.geometry,3065774770,15065095⟩,
  ⟨389,394,1,.geometry,3375136174,15749434⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 52572417521 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3419401163,15086293⟩,
  ⟨398,402,1,.geometry,3428909350,14327124⟩,
  ⟨402,407,1,.geometry,3371395824,13324701⟩,
  ⟨407,411,1,.geometry,3123268837,11703487⟩,
  ⟨411,418,1,.geometry,3342874048,11841278⟩,
  ⟨418,452,1,.geometry,3183580540,10681931⟩,
  ⟨452,458,1,.geometry,3523881793,11171274⟩,
  ⟨458,463,1,.geometry,3190389382,9556791⟩,
  ⟨463,470,1,.geometry,3269485828,9258262⟩,
  ⟨470,475,0,.geometry,3684600218,9851117⟩,
  ⟨475,482,0,.geometry,3317468327,8402794⟩,
  ⟨482,516,0,.geometry,3376243897,8094834⟩,
  ⟨516,522,0,.geometry,3293865716,7484288⟩,
  ⟨522,528,0,.geometry,3323316127,7152036⟩,
  ⟨528,533,0,.geometry,3660277123,7448316⟩,
  ⟨533,540,0,.geometry,3220765248,6200602⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 53891308549 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3301382316,6014984⟩,
  ⟨546,581,0,.geometry,3463172435,5965672⟩,
  ⟨581,589,0,.geometry,3473033054,5655158⟩,
  ⟨589,596,0,.geometry,3405172878,5238029⟩,
  ⟨596,604,0,.geometry,3545552369,5151094⟩,
  ⟨604,611,0,.geometry,3501129620,4807614⟩,
  ⟨611,647,0,.geometry,3375342343,4371078⟩,
  ⟨647,654,0,.geometry,3454226119,4222495⟩,
  ⟨654,662,12,.geometry,3410134559,3943711⟩,
  ⟨662,674,12,.geometry,3625970892,3969981⟩,
  ⟨674,716,12,.geometry,3494752022,3621423⟩,
  ⟨716,728,12,.geometry,3586049111,3515929⟩,
  ⟨728,769,12,.geometry,3527985520,3274212⟩,
  ⟨769,782,12,.geometry,3486327633,3059013⟩,
  ⟨782,795,12,.geometry,3645096522,3024555⟩,
  ⟨795,837,12,.geometry,3542463349,2779769⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 55906405459 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3568137754,2645755⟩,
  ⟨852,866,12,.geometry,3586402818,2511099⟩,
  ⟨866,910,12,.geometry,3584155403,2369572⟩,
  ⟨910,924,12,.geometry,3585456629,2237537⟩,
  ⟨924,968,12,.geometry,3719075519,2190488⟩,
  ⟨968,981,12,.geometry,3665212832,2035434⟩,
  ⟨981,1024,12,.geometry,3737333011,1956205⟩,
  ⟨1024,1037,12,.geometry,3636805031,1794957⟩,
  ⟨1037,1051,12,.geometry,3844198463,1786257⟩,
  ⟨1051,1097,12,.geometry,3709727812,1623253⟩,
  ⟨1097,1155,12,.geometry,3712790790,1529271⟩,
  ⟨1155,1182,12,.geometry,3869816792,1498347⟩,
  ⟨1182,1238,12,.geometry,3866133247,1407455⟩,
  ⟨1238,1291,12,.geometry,3927296319,1344159⟩,
  ⟨1291,1345,12,.geometry,3896300179,1252258⟩,
  ⟨1345,1355,12,.geometry,1374861114,423057⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 208086 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 208086 57312308817 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1355,1372,12,.off,2680281166,0⟩,
  ⟨1372,1377,12,.off,4007651744,0⟩,
  ⟨1377,1410,12,.off,4026061834,0⟩,
  ⟨1410,1415,11,.off,4161918487,0⟩,
  ⟨1415,1420,11,.off,4077454166,0⟩,
  ⟨1420,1425,11,.off,4208597462,0⟩,
  ⟨1425,1429,11,.off,4134825587,0⟩,
  ⟨1429,1433,11,.off,4150148719,0⟩,
  ⟨1433,1439,11,.off,4313511939,0⟩,
  ⟨1439,1443,11,.off,4355438756,0⟩,
  ⟨1443,1476,11,.off,4329848878,0⟩,
  ⟨1476,1480,11,.off,4348394856,0⟩,
  ⟨1480,1485,11,.off,4333782004,0⟩,
  ⟨1485,1490,11,.off,4402793218,0⟩,
  ⟨1490,1495,11,.off,4527180328,0⟩,
  ⟨1495,1499,11,.off,4569865256,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 446767 208086 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 208086 446767 66627754400 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1499,1539,11,.off,4526105790,0⟩,
  ⟨1539,1540,11,.off,197521668,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 470096 446767 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 446767 470096 4723627458 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 147949252143 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67779767353) (y := 80169484790) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234234612346 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86285360203) (y := 147949252143) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M200_919 (atoms : Atoms) : Ideal.Paid params 200 919 121370398294 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 919)
    (x := 61068776914) (y := 60301621380) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M919_4345 (atoms : Atoms) : Ideal.Paid params 919 4345 109310751401 [] :=
  Ideal.Paid.append (o := params) (a := 919) (b := 1996) (c := 4345)
    (x := 55759918361) (y := 53550833040) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M200_4345 (atoms : Atoms) : Ideal.Paid params 200 4345 230681149695 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 919) (c := 4345)
    (x := 121370398294) (y := 109310751401) (xs := []) (ys := [])
    (by decide) (by decide) (M200_919 atoms) (M919_4345 atoms)

private theorem M29_4345 (atoms : Atoms) : Ideal.Paid params 29 4345 464915762041 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 4345)
    (x := 234234612346) (y := 230681149695) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_4345 atoms)

private theorem M9475_45110 (atoms : Atoms) : Ideal.Paid params 9475 45110 106463726070 [] :=
  Ideal.Paid.append (o := params) (a := 9475) (b := 20670) (c := 45110)
    (x := 52572417521) (y := 53891308549) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M4345_45110 (atoms : Atoms) : Ideal.Paid params 4345 45110 159128431098 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 45110)
    (x := 52664705028) (y := 106463726070) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M9475_45110 atoms)

private theorem M45110_208086 (atoms : Atoms) : Ideal.Paid params 45110 208086 113218714276 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 98458) (c := 208086)
    (x := 55906405459) (y := 57312308817) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M208086_470096 (atoms : Atoms) : Ideal.Paid params 208086 470096 71351381858 [] :=
  Ideal.Paid.append (o := params) (a := 208086) (b := 446767) (c := 470096)
    (x := 66627754400) (y := 4723627458) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M45110_470096 (atoms : Atoms) : Ideal.Paid params 45110 470096 184570096134 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 208086) (c := 470096)
    (x := 113218714276) (y := 71351381858) (xs := []) (ys := [])
    (by decide) (by decide) (M45110_208086 atoms) (M208086_470096 atoms)

private theorem M4345_470096 (atoms : Atoms) : Ideal.Paid params 4345 470096 343698527232 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 45110) (c := 470096)
    (x := 159128431098) (y := 184570096134) (xs := []) (ys := [])
    (by decide) (by decide) (M4345_45110 atoms) (M45110_470096 atoms)

private theorem M29_470096 (atoms : Atoms) : Ideal.Paid params 29 470096 808614289273 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 4345) (c := 470096)
    (x := 464915762041) (y := 343698527232) (xs := []) (ys := [])
    (by decide) (by decide) (M29_4345 atoms) (M4345_470096 atoms)

private theorem budget : ticks 191345064803 ≤ params.sharpMainLo - ticks 808614289273 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 191345064803 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 808614289273) (amount := 191345064803)
    valid logRange (M29_470096 atoms) budget

end Ideal.G498
