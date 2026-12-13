import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G510 and Blocks.VerifiedGroups.V510. -/
namespace Ideal.G510

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨9601804800000000,9659415628800000,29,501028⟩
def heads : Array DesignQuote := #[
  ⟨1,4,4618199091615746238,1540961203485693197,6501587446724307849719423⟩,
  ⟨1,5,8947138295029121647,2440866368250960221,6039464809579687929028582⟩,
  ⟨2,5,11515785536961082745,2760383258212560648,5927917966130986568861827⟩,
  ⟨2,6,20985202383935929540,4336986772999350095,5578338126394431413339229⟩,
  ⟨2,7,33843972228033230293,6363290087819119889,5297479109853951202919365⟩,
  ⟨2,8,50658383201454553416,8876865851915772267,5089415273616032594426505⟩,
  ⟨3,8,76430487066377705439,11575554896670557458,5021796035859859597279965⟩,
  ⟨4,8,113101609067614621051,14930819284400232823,5005687235077731796687702⟩,
  ⟨5,8,153447444420099778444,18181370498803885034,5000933818453497363726050⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17881726223,633747292⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16691159484,555438678⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13913210353,392898333⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12524262824,321907141⟩,
  ⟨22,24,8,.progression 5,11929006081,293470307⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10893788337,247230510⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86277845563 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9639605207,196713870⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8644930397,160969179⟩,
  ⟨35,66,8,.progression 5,8359901938,151473456⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 5,7601787683,127646210⟩,
  ⟨70,72,8,.progression 5,7167175515,114982530⟩,
  ⟨72,75,8,.progression 5,6970120045,109516702⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,8,.progression 4,6435696049,94922009⟩,
  ⟨79,80,8,.progression 4,6123818876,86879495⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 4,5706219457,76704494⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67769063112 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5232329200,65951451⟩,
  ⟨84,85,7,.progression 3,9951409846,120570374⟩,
  ⟨85,86,7,.progression 3,9396168448,108927079⟩,
  ⟨86,87,7,.progression 3,4489095860,50299503⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 2,7861251150,79527502⟩,
  ⟨90,91,7,.progression 2,3700069139,35694839⟩,
  ⟨91,92,7,.progression 2,3645935955,34769862⟩,
  ⟨92,93,7,.progression 1,6758082021,60747379⟩,
  ⟨93,94,7,.progression 1,3228262213,28029786⟩,
  ⟨94,95,7,.progression 1,3109753570,26266483⟩,
  ⟨95,96,7,.progression 1,5964262580,48885240⟩,
  ⟨96,97,7,.progression 1,5632065884,44356284⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10401967865,77163851⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80151843364 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2403343540,16788038⟩,
  ⟨129,130,7,.progression 0,6725573426,44685010⟩,
  ⟨130,131,7,.progression 0,6406125639,41151598⟩,
  ⟨131,132,7,.progression 0,2022395907,12531744⟩,
  ⟨132,133,7,.progression 0,3906294265,23680365⟩,
  ⟨133,134,7,.progression 12,5596204623,32781116⟩,
  ⟨134,135,7,.progression 12,3603369954,20546436⟩,
  ⟨135,136,6,.progression 12,1734223150,9606791⟩,
  ⟨136,137,6,.progression 12,6519168360,34538026⟩,
  ⟨137,138,6,.progression 12,1536805472,7818375⟩,
  ⟨138,139,6,.progression 12,4433226264,21977322⟩,
  ⟨139,140,6,.progression 12,4245715555,20478713⟩,
  ⟨140,141,6,.progression 12,4038107212,18898379⟩,
  ⟨141,142,6,.progression 12,3862819465,17627953⟩,
  ⟨142,143,6,.progression 12,3673022340,16319255⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61045824293 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 12,4673518637,20292361⟩,
  ⟨144,145,6,.progression 12,5554009844,23573853⟩,
  ⟨145,146,6,.progression 12,3154107108,13094499⟩,
  ⟨146,147,6,.progression 11,3043143051,12430969⟩,
  ⟨147,148,6,.progression 11,2903033779,11514421⟩,
  ⟨148,149,6,.progression 11,2762446411,10640604⟩,
  ⟨149,150,6,.progression 11,4418302774,16632727⟩,
  ⟨150,151,6,.progression 11,5045900596,18512896⟩,
  ⟨151,152,6,.progression 11,3988750218,14271198⟩,
  ⟨152,153,6,.progression 11,3827644960,13451516⟩,
  ⟨153,154,6,.progression 11,2915753750,10052188⟩,
  ⟨154,155,6,.progression 11,4162029602,14106460⟩,
  ⟨155,156,6,.progression 11,2666289973,8929881⟩,
  ⟨156,157,6,.progression 11,4419520558,14604075⟩,
  ⟨157,158,6,.progression 11,3021769819,9900573⟩,
  ⟨158,159,6,.progression 11,3480171397,11333206⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60259733904 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 11,3311869960,10734071⟩,
  ⟨160,161,6,.progression 10,3683717674,11889491⟩,
  ⟨161,162,6,.progression 10,4513549059,14308297⟩,
  ⟨162,163,6,.progression 10,3820452356,11920817⟩,
  ⟨163,192,6,.progression 10,2743087935,8457024⟩,
  ⟨192,193,6,.progression 10,3484190010,10625458⟩,
  ⟨193,194,6,.progression 10,3331402233,10081302⟩,
  ⟨194,195,6,.progression 10,3608055288,10866061⟩,
  ⟨195,196,6,.progression 10,2279598509,6839477⟩,
  ⟨196,197,6,.progression 10,5062567761,15181663⟩,
  ⟨197,198,5,.progression 10,3103538887,9331024⟩,
  ⟨198,199,5,.progression 10,4284918605,12950180⟩,
  ⟨199,200,5,.progression 10,3131929374,9548753⟩,
  ⟨200,201,5,.progression 10,3000551821,9237152⟩,
  ⟨201,202,5,.progression 10,3146977230,9816749⟩,
  ⟨202,256,5,.progression 10,3008174370,9524062⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 55685892653 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3917885730,12621745⟩,
  ⟨257,258,5,.progression 10,2754071887,9033416⟩,
  ⟨258,260,5,.progression 10,3572018082,11996984⟩,
  ⟨260,261,5,.progression 10,3864970233,13297358⟩,
  ⟨261,262,5,.progression 10,2824759707,9969325⟩,
  ⟨262,264,5,.progression 10,2902293775,10538221⟩,
  ⟨264,265,5,.progression 10,4563931606,17044447⟩,
  ⟨265,266,5,.progression 10,2837730329,10947440⟩,
  ⟨266,267,5,.progression 10,3254717004,12968985⟩,
  ⟨267,269,5,.progression 10,2590014479,10682721⟩,
  ⟨269,270,5,.progression 10,3478299560,14818284⟩,
  ⟨270,271,5,.progression 10,3475096907,15381697⟩,
  ⟨271,273,5,.progression 10,3333321988,15274665⟩,
  ⟨273,274,5,.progression 10,3471219347,16552664⟩,
  ⟨274,275,5,.progression 10,3182499691,15778925⟩,
  ⟨275,277,5,.progression 10,3182477153,16395540⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 53418609895 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,5,.progression 10,3169864995,17017707⟩,
  ⟨278,279,5,.progression 10,3157783682,17651414⟩,
  ⟨279,281,5,.progression 10,3482175296,20325536⟩,
  ⟨281,282,5,.progression 10,2896821237,17594048⟩,
  ⟨282,283,4,.progression 10,3412704920,21639151⟩,
  ⟨283,284,4,.progression 10,3166723254,20960297⟩,
  ⟨284,286,4,.progression 10,3232529723,22320043⟩,
  ⟨286,287,4,.progression 10,3556291489,25723372⟩,
  ⟨287,288,4,.progression 10,3041709224,23044899⟩,
  ⟨288,290,4,.progression 10,3430189810,27154047⟩,
  ⟨290,291,4,.progression 10,2713185868,22444303⟩,
  ⟨291,320,4,.progression 9,3623716611,31349966⟩,
  ⟨320,322,4,.progression 9,3016325808,27255197⟩,
  ⟨322,323,4,.progression 9,3041163487,28626131⟩,
  ⟨323,325,4,.progression 9,3609680104,35468409⟩,
  ⟨325,326,3,.progression 9,3514428252,36195439⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 52460063719 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3301377825,34898647⟩,
  ⟨327,328,3,.geometry,3101814635,31096537⟩,
  ⟨328,330,3,.geometry,3147446171,29923412⟩,
  ⟨330,331,3,.geometry,3180075125,28611842⟩,
  ⟨331,332,3,.geometry,3098001788,26368988⟩,
  ⟨332,334,3,.geometry,3534333445,28501248⟩,
  ⟨334,335,3,.geometry,3290629258,25120148⟩,
  ⟨335,336,3,.geometry,3202064749,23121929⟩,
  ⟨336,340,2,.geometry,3113615296,21257389⟩,
  ⟨340,341,2,.geometry,3542996154,22957394⟩,
  ⟨341,345,2,.geometry,3390413842,20825390⟩,
  ⟨345,349,2,.geometry,3044927271,17709065⟩,
  ⟨349,352,2,.geometry,3296599608,18185908⟩,
  ⟨352,384,2,.geometry,3340882519,17475436⟩,
  ⟨384,389,2,.geometry,3054756981,15093635⟩,
  ⟨389,394,1,.geometry,3363284606,15779270⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 52380145511 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3406798943,15114873⟩,
  ⟨398,402,1,.geometry,3415671125,14354265⟩,
  ⟨402,407,1,.geometry,3357753801,13349943⟩,
  ⟨407,411,1,.geometry,3110056051,11725659⟩,
  ⟨411,418,1,.geometry,3328060722,11863710⟩,
  ⟨418,452,1,.geometry,3168836196,10702167⟩,
  ⟨452,458,1,.geometry,3506799184,11192437⟩,
  ⟨458,463,1,.geometry,3174212342,9574895⟩,
  ⟨463,470,1,.geometry,3252162469,9275801⟩,
  ⟨470,475,1,.geometry,3665903618,9869779⟩,
  ⟨475,482,0,.geometry,3305876211,8418712⟩,
  ⟨482,516,0,.geometry,3363872849,8110169⟩,
  ⟨516,522,0,.geometry,3281228902,7498466⟩,
  ⟨522,528,0,.geometry,3309966715,7165585⟩,
  ⟨528,533,0,.geometry,3644869280,7462426⟩,
  ⟨533,540,0,.geometry,3206572153,6212349⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 53660531797 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3286164616,6026378⟩,
  ⟨546,581,0,.geometry,3446471229,5976973⟩,
  ⟨581,589,0,.geometry,3455517807,5665871⟩,
  ⟨589,596,0,.geometry,3387216804,5247951⟩,
  ⟨596,604,0,.geometry,3526012460,5160853⟩,
  ⟨604,611,0,.geometry,3480988425,4816722⟩,
  ⟨611,647,0,.geometry,3355053286,4379359⟩,
  ⟨647,654,0,.geometry,3432561043,4230494⟩,
  ⟨654,662,0,.geometry,3395758341,3951182⟩,
  ⟨662,674,12,.geometry,3612206436,3977501⟩,
  ⟨674,716,12,.geometry,3480850861,3628283⟩,
  ⟨716,728,12,.geometry,3571106260,3522589⟩,
  ⟨728,769,12,.geometry,3512599554,3280414⟩,
  ⟨769,782,12,.geometry,3470408057,3064808⟩,
  ⟨782,795,12,.geometry,3627682685,3030284⟩,
  ⟨795,837,12,.geometry,3524768656,2785035⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 55634111217 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3549502399,2650766⟩,
  ⟨852,866,12,.geometry,3566820074,2515856⟩,
  ⟨866,910,12,.geometry,3563707685,2374061⟩,
  ⟨910,924,12,.geometry,3564094039,2241775⟩,
  ⟨924,968,12,.geometry,3695947351,2194637⟩,
  ⟨968,981,12,.geometry,3641422200,2039289⟩,
  ⟨981,1024,12,.geometry,3712024823,1959911⟩,
  ⟨1024,1037,12,.geometry,3611139215,1798357⟩,
  ⟨1037,1051,12,.geometry,3815916079,1789640⟩,
  ⟨1051,1097,12,.geometry,3681301878,1626328⟩,
  ⟨1097,1155,12,.geometry,3683176456,1532168⟩,
  ⟨1155,1182,12,.geometry,3837683170,1501185⟩,
  ⟨1182,1238,12,.geometry,3832745536,1410120⟩,
  ⟨1238,1291,12,.geometry,3892050880,1346704⟩,
  ⟨1291,1345,12,.geometry,3859966666,1254630⟩,
  ⟨1345,1367,12,.geometry,3252150854,998242⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 212970 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 212970 58788882974 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1367,1372,12,.off,763984006,0⟩,
  ⟨1372,1377,12,.off,3967359415,0⟩,
  ⟨1377,1410,12,.off,3984099662,0⟩,
  ⟨1410,1415,12,.off,4126720537,0⟩,
  ⟨1415,1420,11,.off,4051653099,0⟩,
  ⟨1420,1425,11,.off,4180808709,0⟩,
  ⟨1425,1429,11,.off,4106356631,0⟩,
  ⟨1429,1433,11,.off,4120358744,0⟩,
  ⟨1433,1439,11,.off,4281248658,0⟩,
  ⟨1439,1443,11,.off,4321513137,0⟩,
  ⟨1443,1476,11,.off,4294731060,0⟩,
  ⟨1476,1480,11,.off,4311701932,0⟩,
  ⟨1480,1485,11,.off,4295745770,0⟩,
  ⟨1485,1490,11,.off,4362649564,0⟩,
  ⟨1490,1495,11,.off,4484287863,0⟩,
  ⟨1495,1499,11,.off,4524915935,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 446767 212970 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 212970 446767 64178134722 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1499,1539,11,.off,4479906282,0⟩,
  ⟨1539,1544,11,.off,4619179262,0⟩,
  ⟨1544,1546,11,.off,1666088792,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 501028 446767 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 446767 501028 10765174336 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 147920906476 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67769063112) (y := 80151843364) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234198752039 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86277845563) (y := 147920906476) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M200_919 (atoms : Atoms) : Ideal.Paid params 200 919 121305558197 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 919)
    (x := 61045824293) (y := 60259733904) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M919_4345 (atoms : Atoms) : Ideal.Paid params 919 4345 109104502548 [] :=
  Ideal.Paid.append (o := params) (a := 919) (b := 1996) (c := 4345)
    (x := 55685892653) (y := 53418609895) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M200_4345 (atoms : Atoms) : Ideal.Paid params 200 4345 230410060745 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 919) (c := 4345)
    (x := 121305558197) (y := 109104502548) (xs := []) (ys := [])
    (by decide) (by decide) (M200_919 atoms) (M919_4345 atoms)

private theorem M29_4345 (atoms : Atoms) : Ideal.Paid params 29 4345 464608812784 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 4345)
    (x := 234198752039) (y := 230410060745) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_4345 atoms)

private theorem M9475_45110 (atoms : Atoms) : Ideal.Paid params 9475 45110 106040677308 [] :=
  Ideal.Paid.append (o := params) (a := 9475) (b := 20670) (c := 45110)
    (x := 52380145511) (y := 53660531797) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M4345_45110 (atoms : Atoms) : Ideal.Paid params 4345 45110 158500741027 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 45110)
    (x := 52460063719) (y := 106040677308) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M9475_45110 atoms)

private theorem M45110_212970 (atoms : Atoms) : Ideal.Paid params 45110 212970 114422994191 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 98458) (c := 212970)
    (x := 55634111217) (y := 58788882974) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M212970_501028 (atoms : Atoms) : Ideal.Paid params 212970 501028 74943309058 [] :=
  Ideal.Paid.append (o := params) (a := 212970) (b := 446767) (c := 501028)
    (x := 64178134722) (y := 10765174336) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M45110_501028 (atoms : Atoms) : Ideal.Paid params 45110 501028 189366303249 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 212970) (c := 501028)
    (x := 114422994191) (y := 74943309058) (xs := []) (ys := [])
    (by decide) (by decide) (M45110_212970 atoms) (M212970_501028 atoms)

private theorem M4345_501028 (atoms : Atoms) : Ideal.Paid params 4345 501028 347867044276 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 45110) (c := 501028)
    (x := 158500741027) (y := 189366303249) (xs := []) (ys := [])
    (by decide) (by decide) (M4345_45110 atoms) (M45110_501028 atoms)

private theorem M29_501028 (atoms : Atoms) : Ideal.Paid params 29 501028 812475857060 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 4345) (c := 501028)
    (x := 464608812784) (y := 347867044276) (xs := []) (ys := [])
    (by decide) (by decide) (M29_4345 atoms) (M4345_501028 atoms)

private theorem budget : ticks 187484882179 ≤ params.sharpMainLo - ticks 812475857060 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 187484882179 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 812475857060) (amount := 187484882179)
    valid logRange (M29_501028 atoms) budget

end Ideal.G510
