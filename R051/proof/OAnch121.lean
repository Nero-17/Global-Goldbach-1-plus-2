import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G121 and Blocks.VerifiedGroups.V121. -/
namespace Ideal.G121

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨176890000000000,181312250000000,23,97451⟩
def heads : Array DesignQuote := #[
  ⟨1,4,32478490367911688817,10837100787212274404,6206061626763929331352274⟩,
  ⟨1,5,62922685359206390798,17165853871607893970,5764944501332179452408117⟩,
  ⟨2,5,80987214433786656641,19412916764494428558,5658467953814170860938838⟩,
  ⟨2,6,147582897239736780343,30500678839599900253,5324778059360411793030650⟩,
  ⟨2,7,238014948021129029684,44751039717272733523,5056685323645425875224072⟩,
  ⟨3,7,342057666804674361836,55823987295457803487,5010894070322948966095171⟩,
  ⟨4,7,466081354705890600308,67331888503225868279,5001783353831452695247725⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,6,.progression 4,22802139261,1050571943⟩,
  ⟨4,5,7,.geometry,0,0⟩,
  ⟨5,6,7,.geometry,0,0⟩,
  ⟨6,7,7,.geometry,0,0⟩,
  ⟨7,8,7,.geometry,0,0⟩,
  ⟨8,9,7,.geometry,0,0⟩,
  ⟨9,10,6,.progression 4,17931983016,676145813⟩,
  ⟨10,11,7,.geometry,0,0⟩,
  ⟨11,12,6,.progression 4,16741570277,597753751⟩,
  ⟨12,13,7,.geometry,0,0⟩,
  ⟨13,14,7,.geometry,0,0⟩,
  ⟨14,15,7,.geometry,0,0⟩,
  ⟨15,16,7,.geometry,0,0⟩,
  ⟨16,17,7,.geometry,0,0⟩,
  ⟨17,18,6,.progression 4,13964088417,435302124⟩,
  ⟨18,19,7,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74199554602 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,7,.geometry,0,0⟩,
  ⟨20,22,6,.progression 3,12575447616,361811858⟩,
  ⟨22,24,6,.progression 3,11980339853,332268872⟩,
  ⟨24,25,7,.geometry,0,0⟩,
  ⟨25,27,6,.progression 3,10945411954,284280288⟩,
  ⟨27,28,7,.geometry,0,0⟩,
  ⟨28,29,7,.geometry,0,0⟩,
  ⟨29,31,6,.progression 2,9691642118,228680704⟩,
  ⟨31,32,7,.geometry,0,0⟩,
  ⟨32,33,7,.geometry,0,0⟩,
  ⟨33,35,5,.progression 1,8696049092,188638081⟩,
  ⟨35,66,5,.progression 1,8410588719,177931242⟩,
  ⟨66,67,7,.geometry,0,0⟩,
  ⟨67,70,5,.progression 1,7651334793,151078074⟩,
  ⟨70,72,5,.progression 1,7216082460,136817449⟩,
  ⟨72,75,5,.progression 0,7018746593,130626559⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86177776325 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,7,.geometry,0,0⟩,
  ⟨76,79,5,.progression 0,6483568269,113422443⟩,
  ⟨79,80,5,.progression 0,6171263746,104034702⟩,
  ⟨80,81,7,.geometry,0,0⟩,
  ⟨81,82,5,.progression 0,5753185920,92163096⟩,
  ⟨82,83,7,.geometry,0,0⟩,
  ⟨83,84,5,.progression 0,5279167283,79759057⟩,
  ⟨84,85,5,.progression 0,10044977228,147033300⟩,
  ⟨85,86,5,.progression 10,9489637583,133189030⟩,
  ⟨86,87,5,.progression 10,4535804118,61494938⟩,
  ⟨87,88,7,.geometry,0,0⟩,
  ⟨88,89,7,.geometry,0,0⟩,
  ⟨89,90,5,.progression 10,7954624214,98061010⟩,
  ⟨90,91,5,.progression 10,3746767092,44371272⟩,
  ⟨91,92,5,.progression 10,3692642560,43312967⟩,
  ⟨92,93,5,.progression 10,6851571575,76748850⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 70996800253 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,5,.progression 10,3275041466,35751501⟩,
  ⟨94,95,5,.progression 10,3156567288,33780658⟩,
  ⟨95,96,5,.progression 10,6057978080,63489093⟩,
  ⟨96,97,5,.progression 10,5725912405,58440118⟩,
  ⟨97,98,7,.geometry,0,0⟩,
  ⟨98,99,5,.progression 10,10590106844,104735873⟩,
  ⟨99,128,7,.geometry,0,0⟩,
  ⟨128,129,5,.progression 9,2450504481,23075067⟩,
  ⟨129,130,5,.progression 9,6867422313,62130481⟩,
  ⟨130,131,5,.progression 9,6548252330,57722485⟩,
  ⟨131,132,5,.progression 9,2069881056,17764031⟩,
  ⟨132,133,5,.progression 9,4001414575,33807580⟩,
  ⟨133,134,5,.progression 9,5739189606,47573470⟩,
  ⟨134,135,4,.progression 9,3698195234,30257336⟩,
  ⟨135,136,4,.progression 9,1781114334,14386980⟩,
  ⟨136,137,4,.progression 9,6704669893,53234160⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 69302398738 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,4,.progression 9,1582732848,12406986⟩,
  ⟨138,139,4,.progression 9,4570175761,35594986⟩,
  ⟨139,140,4,.progression 9,4381801390,33952083⟩,
  ⟨140,141,4,.progression 9,4173259074,32227317⟩,
  ⟨141,142,4,.progression 8,3997204382,30483176⟩,
  ⟨142,143,4,.progression 8,3806599787,28520382⟩,
  ⟨143,144,4,.progression 8,4850700358,35831748⟩,
  ⟨144,145,4,.progression 8,5774341853,42113572⟩,
  ⟨145,146,4,.progression 8,3285624992,23704034⟩,
  ⟨146,147,4,.progression 8,3174255990,22781485⟩,
  ⟨147,148,4,.progression 8,3033652689,21668737⟩,
  ⟨148,149,4,.progression 8,2892593992,20613310⟩,
  ⟨149,150,4,.progression 8,4634624489,33031908⟩,
  ⟨150,151,4,.progression 8,5304716026,37910633⟩,
  ⟨151,152,4,.progression 8,4203824529,30221325⟩,
  ⟨152,153,4,.progression 8,4042301995,29256844⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 64178728681 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,4,.progression 8,3087129715,22577996⟩,
  ⟨154,155,4,.progression 8,4418637539,32744018⟩,
  ⟨155,156,4,.progression 8,2837152947,21286591⟩,
  ⟨156,157,4,.progression 8,4718114862,36094966⟩,
  ⟨157,158,4,.progression 8,3234861287,25190412⟩,
  ⟨158,159,4,.progression 8,3735711411,29626500⟩,
  ⟨159,160,4,.progression 8,3567259898,28978508⟩,
  ⟨160,161,4,.progression 8,3981568620,33165415⟩,
  ⟨161,162,4,.progression 8,4896442700,41906107⟩,
  ⟨162,163,4,.progression 8,4160819068,36668210⟩,
  ⟨163,192,4,.progression 8,2998415981,27159859⟩,
  ⟨192,193,4,.progression 8,3824764944,35771047⟩,
  ⟨193,194,4,.progression 8,3672157693,35417270⟩,
  ⟨194,195,4,.progression 8,3991619786,39548701⟩,
  ⟨195,196,4,.progression 8,2535554242,26129078⟩,
  ⟨196,197,3,.progression 8,5646882221,60547653⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 61839905245 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,3,.progression 8,3472087154,38711931⟩,
  ⟨198,199,3,.progression 8,4809408965,55683490⟩,
  ⟨199,200,3,.progression 8,3528922592,42674782⟩,
  ⟨200,201,3,.progression 8,3392420728,42575384⟩,
  ⟨201,202,3,.progression 8,3572093838,46747150⟩,
  ⟨202,256,3,.progression 8,3427977888,46698055⟩,
  ⟨256,257,3,.progression 8,4483366571,63650584⟩,
  ⟨257,258,3,.progression 8,3164294583,46681668⟩,
  ⟨258,260,2,.progression 8,4118866404,63701443⟩,
  ⟨260,261,2,.progression 8,4465032512,72278687⟩,
  ⟨261,262,2,.progression 8,3269602914,55358439⟩,
  ⟨262,264,2,.progression 8,3366400044,59738303⟩,
  ⟨264,265,2,.progression 8,5304596972,98361464⟩,
  ⟨265,266,2,.progression 7,3305993511,64207090⟩,
  ⟨266,267,1,.progression 7,3799226128,77054820⟩,
  ⟨267,269,1,.progression 7,3028077834,64253041⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 61446744969 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,1,.progression 7,4072655750,90045266⟩,
  ⟨270,271,1,.progression 7,4076155070,94485733⟩,
  ⟨271,273,1,.geometry,3916275793,88723863⟩,
  ⟨273,274,1,.geometry,4086123152,87398418⟩,
  ⟨274,275,1,.geometry,3753458379,75959016⟩,
  ⟨275,277,1,.geometry,3760698067,72120049⟩,
  ⟨277,278,1,.geometry,3753792971,67984436⟩,
  ⟨278,279,1,.geometry,3747529051,64199344⟩,
  ⟨279,281,1,.geometry,4142316588,66878290⟩,
  ⟨281,282,1,.geometry,3453734924,52818552⟩,
  ⟨282,283,0,.geometry,4068128048,58828027⟩,
  ⟨283,284,0,.geometry,3778264169,51838775⟩,
  ⟨284,286,0,.geometry,3860288978,50295736⟩,
  ⟨286,287,0,.geometry,4251344307,52333537⟩,
  ⟨287,288,0,.geometry,3640126096,42339181⟩,
  ⟨288,290,0,.geometry,4109419868,45292576⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 63531852010 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3254063438,33973810⟩,
  ⟨291,320,0,.geometry,4351273836,42970507⟩,
  ⟨320,322,0,.geometry,3626553203,33809744⟩,
  ⟨322,323,0,.geometry,3660960297,32330880⟩,
  ⟨323,325,0,.geometry,4351227097,36295912⟩,
  ⟨325,326,0,.geometry,4249316659,33359299⟩,
  ⟨326,327,0,.geometry,4007400065,29714333⟩,
  ⟨327,328,0,.geometry,3780419175,26477042⟩,
  ⟨328,330,10,.geometry,3849129747,25478191⟩,
  ⟨330,331,10,.geometry,3888751529,24361463⟩,
  ⟨331,332,10,.geometry,3788118354,22451795⟩,
  ⟨332,334,10,.geometry,4321356006,24267305⟩,
  ⟨334,335,10,.geometry,4023116090,21388481⟩,
  ⟨335,336,10,.geometry,3914582206,19687106⟩,
  ⟨336,340,10,.geometry,3807772147,18099553⟩,
  ⟨340,341,10,.geometry,4344872927,19547022⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 63663125219 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,10,.geometry,4169971791,17731737⟩,
  ⟨345,349,10,.geometry,3756714329,15078353⟩,
  ⟨349,352,10,.geometry,4079921712,15484365⟩,
  ⟨352,384,10,.geometry,4148180663,14879439⟩,
  ⟨384,389,10,.geometry,3806607233,12851462⟩,
  ⟨389,394,10,.geometry,4207934494,13435251⟩,
  ⟨394,398,10,.geometry,4282741957,12869557⟩,
  ⟨398,402,10,.geometry,4314478699,12221944⟩,
  ⟨402,407,10,.geometry,4262779083,11366820⟩,
  ⟨407,411,10,.geometry,3968046786,9983827⟩,
  ⟨411,418,10,.geometry,4269266115,10101378⟩,
  ⟨418,452,10,.geometry,4086917723,9112387⟩,
  ⟨452,458,10,.geometry,4549040062,9529837⟩,
  ⟨458,463,10,.geometry,4142117461,8152583⟩,
  ⟨463,470,10,.geometry,4269553299,7897926⟩,
  ⟨470,475,10,.geometry,4843536602,8403681⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 67346908556 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,10,.geometry,4403257167,7168171⟩,
  ⟨482,516,10,.geometry,4526684121,6905469⟩,
  ⟨516,522,9,.geometry,4460104803,6384639⟩,
  ⟨522,528,9,.geometry,4514622510,6101214⟩,
  ⟨528,533,9,.geometry,4989608556,6353974⟩,
  ⟨533,540,9,.geometry,4406032664,5289591⟩,
  ⟨540,546,9,.geometry,4532729338,5131255⟩,
  ⟨546,581,9,.geometry,4772977840,5089201⟩,
  ⟨581,589,9,.geometry,4805414244,4824321⟩,
  ⟨589,596,9,.geometry,4730801392,4468487⟩,
  ⟨596,601,9,.geometry,3195032596,2866593⟩,
  ⟨601,604,9,.off,1750544857,0⟩,
  ⟨604,611,9,.off,4905545384,0⟩,
  ⟨611,647,9,.off,4750849220,0⟩,
  ⟨647,654,9,.off,4884210070,0⟩,
  ⟨654,662,9,.off,4855893136,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 69975 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 69975 70544890813 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨662,674,9,.off,5212280359,0⟩,
  ⟨674,716,9,.off,5072939346,0⟩,
  ⟨716,728,9,.off,5258164286,0⟩,
  ⟨728,769,9,.off,5226254154,0⟩,
  ⟨769,782,9,.off,5220141525,0⟩,
  ⟨782,795,9,.off,5517687866,0⟩,
  ⟨795,834,9,.off,4323854089,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 97451 69975 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 69975 97451 35831321625 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M39_152 (atoms : Atoms) : Ideal.Paid params 39 152 157174576578 [] :=
  Ideal.Paid.append (o := params) (a := 39) (b := 75) (c := 152)
    (x := 86177776325) (y := 70996800253) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M23_152 (atoms : Atoms) : Ideal.Paid params 23 152 231374131180 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 152)
    (x := 74199554602) (y := 157174576578) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M39_152 atoms)

private theorem M321_1491 (atoms : Atoms) : Ideal.Paid params 321 1491 126018633926 [] :=
  Ideal.Paid.append (o := params) (a := 321) (b := 689) (c := 1491)
    (x := 64178728681) (y := 61839905245) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M152_1491 (atoms : Atoms) : Ideal.Paid params 152 1491 195321032664 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 1491)
    (x := 69302398738) (y := 126018633926) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M321_1491 atoms)

private theorem M23_1491 (atoms : Atoms) : Ideal.Paid params 23 1491 426695163844 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 152) (c := 1491)
    (x := 231374131180) (y := 195321032664) (xs := []) (ys := [])
    (by decide) (by decide) (M23_152 atoms) (M152_1491 atoms)

private theorem M3245_15427 (atoms : Atoms) : Ideal.Paid params 3245 15427 127194977229 [] :=
  Ideal.Paid.append (o := params) (a := 3245) (b := 7073) (c := 15427)
    (x := 63531852010) (y := 63663125219) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1491_15427 (atoms : Atoms) : Ideal.Paid params 1491 15427 188641722198 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 15427)
    (x := 61446744969) (y := 127194977229) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M3245_15427 atoms)

private theorem M33664_97451 (atoms : Atoms) : Ideal.Paid params 33664 97451 106376212438 [] :=
  Ideal.Paid.append (o := params) (a := 33664) (b := 69975) (c := 97451)
    (x := 70544890813) (y := 35831321625) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M15427_97451 (atoms : Atoms) : Ideal.Paid params 15427 97451 173723120994 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 97451)
    (x := 67346908556) (y := 106376212438) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M33664_97451 atoms)

private theorem M1491_97451 (atoms : Atoms) : Ideal.Paid params 1491 97451 362364843192 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 15427) (c := 97451)
    (x := 188641722198) (y := 173723120994) (xs := []) (ys := [])
    (by decide) (by decide) (M1491_15427 atoms) (M15427_97451 atoms)

private theorem M23_97451 (atoms : Atoms) : Ideal.Paid params 23 97451 789060007036 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 1491) (c := 97451)
    (x := 426695163844) (y := 362364843192) (xs := []) (ys := [])
    (by decide) (by decide) (M23_1491 atoms) (M1491_97451 atoms)

private theorem budget : ticks 210811866708 ≤ params.sharpMainLo - ticks 789060007036 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 210811866708 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 789060007036) (amount := 210811866708)
    valid logRange (M23_97451 atoms) budget

end Ideal.G121
