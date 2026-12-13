import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G533 and Blocks.VerifiedGroups.V533. -/
namespace Ideal.G533

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨20506618499072000,21490936187027456,41,845623⟩
def heads : Array DesignQuote := #[
  ⟨1,4,3487016052870023720,1163517971276026890,7174165407890359405588204⟩,
  ⟨1,5,6755623689986643481,1843000251089454667,6664236984290309349798846⟩,
  ⟨2,5,8695105965675065865,2084254633585008799,6541150813076504163918656⟩,
  ⟨2,6,15845081378203990628,3274684683921061901,6155407544361811126026276⟩,
  ⟨2,7,25554220640698403485,4804665008354892535,5845494148984194497292227⟩,
  ⟨2,8,38250105056379997987,6702565206669313634,5615906469236366317785185⟩,
  ⟨2,9,54364562006290356554,8989154949164035949,5450930465866656885550825⟩,
  ⟨2,10,73616944206796447037,11644771587231179593,5308256694771842163828570⟩,
  ⟨2,11,96577537324798742795,14695411209299658900,5198153754898577885194323⟩,
  ⟨3,11,157458808097095628722,20776120352206394904,5065473440373774966964405⟩,
  ⟨4,11,264339628270769348246,30161514924079407870,5026326706350434618779121⟩,
  ⟨5,11,430108171054258899034,43052955213562683552,5009841356589023181908254⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨21,22,11,.progression 8,12583202534,337396412⟩,
  ⟨22,24,11,.progression 8,11987013225,308408337⟩,
  ⟨24,25,12,.geometry,0,0⟩,
  ⟨25,27,11,.progression 8,10950186944,261283977⟩,
  ⟨27,28,12,.geometry,0,0⟩,
  ⟨28,29,12,.geometry,0,0⟩,
  ⟨29,31,11,.progression 7,9694086453,209127117⟩,
  ⟨31,32,12,.geometry,0,0⟩,
  ⟨32,33,12,.geometry,0,0⟩,
  ⟨33,35,11,.progression 7,8697921282,171898037⟩,
  ⟨35,66,11,.progression 6,8412474814,161821203⟩,
  ⟨66,67,12,.geometry,0,0⟩,
  ⟨67,70,11,.progression 6,7653254776,136291478⟩,
  ⟨70,72,11,.progression 5,7218017394,122494614⟩,
  ⟨72,75,11,.progression 5,7020684959,116445579⟩,
  ⟨75,76,12,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 78 41 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 41 78 86042009135 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨76,79,10,.progression 5,6484514003,100827349⟩,
  ⟨79,80,10,.progression 5,6171114499,92300969⟩,
  ⟨80,81,12,.geometry,0,0⟩,
  ⟨81,82,10,.progression 4,5751558676,81481095⟩,
  ⟨82,83,12,.geometry,0,0⟩,
  ⟨83,84,10,.progression 4,5275849753,69703039⟩,
  ⟨84,85,10,.progression 4,10036492469,127536132⟩,
  ⟨85,86,10,.progression 4,9479139561,115341238⟩,
  ⟨86,87,10,.progression 4,4529790621,53309552⟩,
  ⟨87,88,12,.geometry,0,0⟩,
  ⟨88,89,12,.geometry,0,0⟩,
  ⟨89,90,10,.progression 3,7938450310,84147729⟩,
  ⟨90,91,10,.progression 3,3737811321,37853775⟩,
  ⟨91,92,10,.progression 3,3683479040,36894542⟩,
  ⟨92,93,10,.progression 2,6831201638,64477087⟩,
  ⟨93,94,10,.progression 2,3264271324,29694768⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 159 78 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 78 159 74077240490 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨94,95,10,.progression 2,3145332579,27780738⟩,
  ⟨95,96,10,.progression 1,6034499376,51577059⟩,
  ⟨96,97,10,.progression 1,5701109812,46559934⟩,
  ⟨97,98,12,.geometry,0,0⟩,
  ⟨98,99,10,.progression 1,10536999118,81011703⟩,
  ⟨99,128,12,.geometry,0,0⟩,
  ⟨128,129,10,.progression 1,2436411398,17691601⟩,
  ⟨129,130,10,.progression 0,6823102327,47082234⟩,
  ⟨130,131,10,.progression 0,6502563787,43167413⟩,
  ⟨131,132,9,.progression 0,2053970249,13075130⟩,
  ⟨132,133,9,.progression 0,3967829551,24616425⟩,
  ⟨133,134,9,.progression 0,5685443718,34122505⟩,
  ⟨134,135,9,.progression 0,3661381154,21443670⟩,
  ⟨135,136,9,.progression 0,1762495046,10057062⟩,
  ⟨136,137,9,.progression 0,6628853443,36350086⟩,
  ⟨137,138,9,.progression 15,1563472434,8193693⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 337 159 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 159 337 66966193245 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨138,139,9,.progression 15,4511795576,22942831⟩,
  ⟨139,140,9,.progression 15,4322774711,21280843⟩,
  ⟨140,141,9,.progression 15,4113500471,19527344⟩,
  ⟨141,142,9,.progression 15,3936812122,18116914⟩,
  ⟨142,143,9,.progression 15,3745504774,16663096⟩,
  ⟨143,144,9,.progression 15,4768389205,20587023⟩,
  ⟨144,145,9,.progression 15,5670329213,23740547⟩,
  ⟨145,146,9,.progression 15,3222501234,13075282⟩,
  ⟨146,147,9,.progression 15,3110672692,12383215⟩,
  ⟨147,148,9,.progression 15,2969476624,11545747⟩,
  ⟨148,149,9,.progression 15,2827805457,10747863⟩,
  ⟨149,150,9,.progression 15,4525811139,16907911⟩,
  ⟨150,151,9,.progression 14,5172960779,18838450⟩,
  ⟨151,152,9,.progression 14,4093000115,14412615⟩,
  ⟨152,153,9,.progression 14,3930686660,13500106⟩,
  ⟨153,154,9,.progression 14,2997097570,10010072⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 723 337 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 337 723 64183398201 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨154,155,9,.progression 14,4282483757,13931137⟩,
  ⟨155,156,9,.progression 14,2745799567,8757693⟩,
  ⟨156,157,9,.progression 14,4556875023,14182034⟩,
  ⟨157,158,9,.progression 14,3118911373,9535627⟩,
  ⟨158,159,9,.progression 14,3595703973,10828965⟩,
  ⟨159,160,9,.progression 14,3426218968,10156167⟩,
  ⟨160,161,9,.progression 14,3815873667,11166565⟩,
  ⟨161,162,9,.progression 14,4681936832,13557439⟩,
  ⟨162,163,9,.progression 14,3968834621,11399936⟩,
  ⟨163,192,9,.progression 14,2853559460,8155778⟩,
  ⟨192,193,9,.progression 13,3630347232,10255660⟩,
  ⟨193,194,9,.progression 13,3476572084,9645718⟩,
  ⟨194,195,8,.progression 13,3767989352,10317789⟩,
  ⟨195,196,8,.progression 13,2381896126,6423545⟩,
  ⟨196,197,8,.progression 13,5292452072,14112329⟩,
  ⟨197,198,8,.progression 13,3247323026,8587931⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1565 723 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 723 1565 59013791446 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨198,199,8,.progression 13,4488721492,11806717⟩,
  ⟨199,200,8,.progression 13,3285493475,8612953⟩,
  ⟨200,201,8,.progression 13,3151561389,8257765⟩,
  ⟨201,202,8,.progression 13,3310114622,8689914⟩,
  ⟨202,256,8,.progression 13,3168639608,8353749⟩,
  ⟨256,257,8,.progression 13,4133175303,10969677⟩,
  ⟨257,258,8,.progression 13,2909683948,7786441⟩,
  ⟨258,260,8,.progression 13,3780742535,10243188⟩,
  ⟨260,261,7,.progression 13,4097988666,11257598⟩,
  ⟨261,262,7,.progression 13,2997475129,8373038⟩,
  ⟨262,264,7,.progression 13,3082453274,8780865⟩,
  ⟨264,265,7,.progression 13,4851387885,14102313⟩,
  ⟨265,266,7,.progression 13,3019419315,8991741⟩,
  ⟨266,267,7,.progression 13,3466479223,10582544⟩,
  ⟨267,269,7,.progression 13,2761404942,8662150⟩,
  ⟨269,270,7,.progression 13,3712120760,11951216⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3407 1565 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1565 3407 56374283435 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨270,271,6,.progression 13,3712878830,12334553⟩,
  ⟨271,273,6,.progression 13,3560981229,12191017⟩,
  ⟨273,274,6,.progression 13,3707781515,13146148⟩,
  ⟨274,275,6,.progression 13,3398911955,12477120⟩,
  ⟨275,277,6,.progression 13,3398409455,12914237⟩,
  ⟨277,278,6,.progression 13,3384414615,13353347⟩,
  ⟨278,279,5,.progression 13,3370629251,13803771⟩,
  ⟨279,281,5,.progression 13,3710592802,15842745⟩,
  ⟨281,282,5,.progression 13,3081885040,13676084⟩,
  ⟨282,283,5,.progression 13,3624240857,16774921⟩,
  ⟨283,284,5,.progression 13,3363267042,16210534⟩,
  ⟨284,286,5,.progression 13,3433422111,17225783⟩,
  ⟨286,287,5,.progression 13,3777634723,19810602⟩,
  ⟨287,288,5,.progression 13,3231316299,17714110⟩,
  ⟨288,290,5,.progression 13,3644335035,20838652⟩,
  ⟨290,291,5,.progression 13,2882832890,17198614⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7426 3407 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3407 7426 55529045887 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨291,320,5,.progression 13,3850669313,23993798⟩,
  ⟨320,322,4,.progression 13,3201516457,20890680⟩,
  ⟨322,323,4,.progression 13,3222145602,21968809⟩,
  ⟨323,325,4,.progression 13,3817095013,27251810⟩,
  ⟨325,326,4,.progression 12,3714213361,27824241⟩,
  ⟨326,327,4,.progression 12,3490431146,27295864⟩,
  ⟨327,328,4,.progression 12,3280779099,26780305⟩,
  ⟨328,330,4,.progression 12,3330452192,28377553⟩,
  ⟨330,331,4,.progression 12,3366509875,29990166⟩,
  ⟨331,332,4,.geometry,3281179482,29728999⟩,
  ⟨332,334,4,.geometry,3745095616,32132958⟩,
  ⟨334,335,3,.geometry,3486159068,28321029⟩,
  ⟨335,336,3,.geometry,3385768072,26068190⟩,
  ⟨336,340,3,.geometry,3286894737,23966066⟩,
  ⟨340,341,3,.geometry,3743048408,25882690⟩,
  ⟨341,345,3,.geometry,3584773885,23479021⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 16198 7426 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7426 16198 56210683505 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨345,349,3,.geometry,3222267287,19965604⟩,
  ⟨349,352,3,.geometry,3491623170,20503208⟩,
  ⟨352,384,3,.geometry,3541722938,19702205⟩,
  ⟨384,389,3,.geometry,3241642691,17016908⟩,
  ⟨389,394,3,.geometry,3574558662,17789909⟩,
  ⟨394,398,2,.geometry,3619526116,17040853⟩,
  ⟨398,402,2,.geometry,3625546785,16183326⟩,
  ⟨402,407,2,.geometry,3560521635,15051030⟩,
  ⟨407,411,2,.geometry,3294604010,13219775⟩,
  ⟨411,418,2,.geometry,3521731239,13375417⟩,
  ⟨418,452,2,.geometry,3349621174,12065866⟩,
  ⟨452,458,1,.geometry,3701502859,12618608⟩,
  ⟨458,463,1,.geometry,3343419990,10794955⟩,
  ⟨463,470,1,.geometry,3418155775,10457749⟩,
  ⟨470,475,1,.geometry,3844193249,11127413⟩,
  ⟨475,482,1,.geometry,3464024178,9491447⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 35347 16198 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 16198 35347 56051066031 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨482,516,1,.geometry,3528465249,9143588⟩,
  ⟨516,522,1,.geometry,3445406809,8453941⟩,
  ⟨522,528,1,.geometry,3479413546,8078643⟩,
  ⟨528,533,1,.geometry,3835961107,8413308⟩,
  ⟨533,540,1,.geometry,3378738581,7003942⟩,
  ⟨540,546,1,.geometry,3466871709,6794275⟩,
  ⟨546,581,0,.geometry,3638686545,6738575⟩,
  ⟨581,589,0,.geometry,3640659967,6387831⟩,
  ⟨589,596,0,.geometry,3560956223,5916658⟩,
  ⟨596,604,0,.geometry,3698527367,5818461⟩,
  ⟨604,611,0,.geometry,3642929863,5430480⟩,
  ⟨611,647,0,.geometry,3502512202,4937387⟩,
  ⟨647,654,0,.geometry,3574499924,4769554⟩,
  ⟨654,662,0,.geometry,3527093573,4454650⟩,
  ⟨662,674,0,.geometry,3756110568,4484323⟩,
  ⟨674,716,0,.geometry,3625980308,4090606⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 77146 35347 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 35347 77146 57403729763 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨716,728,0,.geometry,3726897008,3971445⟩,
  ⟨728,769,0,.geometry,3672797771,3698411⟩,
  ⟨769,782,0,.geometry,3635944029,3455331⟩,
  ⟨782,795,0,.geometry,3808525423,3416409⟩,
  ⟨795,837,0,.geometry,3708300001,3139909⟩,
  ⟨837,852,15,.geometry,3733346823,2988531⟩,
  ⟨852,866,15,.geometry,3743135018,2836430⟩,
  ⟨866,910,15,.geometry,3731190540,2676566⟩,
  ⟨910,924,15,.geometry,3722615818,2527425⟩,
  ⟨924,968,15,.geometry,3850738346,2474280⟩,
  ⟨968,981,15,.geometry,3784054955,2299137⟩,
  ⟨981,1024,15,.geometry,3847030690,2209644⟩,
  ⟨1024,1037,15,.geometry,3732190093,2027505⟩,
  ⟨1037,1051,15,.geometry,3932407438,2017676⟩,
  ⟨1051,1097,15,.geometry,3782455308,1833554⟩,
  ⟨1097,1155,15,.geometry,3772831635,1727396⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 168388 77146 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 77146 168388 60227760545 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1155,1182,15,.geometry,3918535582,1692465⟩,
  ⟨1182,1238,15,.geometry,3900748701,1589796⟩,
  ⟨1238,1291,15,.geometry,3947911665,1518299⟩,
  ⟨1291,1345,15,.geometry,3901803296,1414492⟩,
  ⟨1345,1372,15,.geometry,4045746840,1382050⟩,
  ⟨1372,1377,15,.geometry,3981356493,1280287⟩,
  ⟨1377,1410,15,.geometry,3983399603,1207072⟩,
  ⟨1410,1415,15,.geometry,4109969252,1171173⟩,
  ⟨1415,1420,15,.geometry,4038368899,1082980⟩,
  ⟨1420,1425,15,.geometry,4180969134,1053980⟩,
  ⟨1425,1426,15,.geometry,1141584966,276328⟩,
  ⟨1426,1429,15,.off,2978165474,0⟩,
  ⟨1429,1433,15,.off,4149081531,0⟩,
  ⟨1433,1439,15,.off,4326646825,0⟩,
  ⟨1439,1443,15,.off,4383458416,0⟩,
  ⟨1443,1476,15,.off,4372915210,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 350057 168388 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 168388 350057 61374330809 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1476,1480,14,.off,4396733699,0⟩,
  ⟨1480,1485,14,.off,4365910627,0⟩,
  ⟨1485,1490,14,.off,4419001480,0⟩,
  ⟨1490,1495,14,.off,4526178640,0⟩,
  ⟨1495,1499,14,.off,4550773073,0⟩,
  ⟨1499,1539,14,.off,4488807181,0⟩,
  ⟨1539,1544,14,.off,4610958297,0⟩,
  ⟨1544,1549,14,.off,4647316883,0⟩,
  ⟨1549,1554,14,.off,4680439074,0⟩,
  ⟨1554,1600,14,.off,4681172592,0⟩,
  ⟨1600,1605,14,.off,4795409961,0⟩,
  ⟨1605,1610,14,.off,4793804819,0⟩,
  ⟨1610,1615,14,.off,4839594650,0⟩,
  ⟨1615,1666,14,.off,4932903809,0⟩,
  ⟨1666,1671,14,.off,5007796510,0⟩,
  ⟨1671,1676,14,.off,5020818281,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 764117 350057 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 350057 764117 74757619576 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1676,1729,14,.off,5151619328,0⟩,
  ⟨1729,1734,14,.off,5189326109,0⟩,
  ⟨1734,3521,14,.off,396968989,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 845623 764117 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 764117 845623 10737914426 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M78_337 (atoms : Atoms) : Ideal.Paid params 78 337 141043433735 [] :=
  Ideal.Paid.append (o := params) (a := 78) (b := 159) (c := 337)
    (x := 74077240490) (y := 66966193245) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M41_337 (atoms : Atoms) : Ideal.Paid params 41 337 227085442870 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 78) (c := 337)
    (x := 86042009135) (y := 141043433735) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M78_337 atoms)

private theorem M337_1565 (atoms : Atoms) : Ideal.Paid params 337 1565 123197189647 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 723) (c := 1565)
    (x := 64183398201) (y := 59013791446) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1565_7426 (atoms : Atoms) : Ideal.Paid params 1565 7426 111903329322 [] :=
  Ideal.Paid.append (o := params) (a := 1565) (b := 3407) (c := 7426)
    (x := 56374283435) (y := 55529045887) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M337_7426 (atoms : Atoms) : Ideal.Paid params 337 7426 235100518969 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 1565) (c := 7426)
    (x := 123197189647) (y := 111903329322) (xs := []) (ys := [])
    (by decide) (by decide) (M337_1565 atoms) (M1565_7426 atoms)

private theorem M41_7426 (atoms : Atoms) : Ideal.Paid params 41 7426 462185961839 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 337) (c := 7426)
    (x := 227085442870) (y := 235100518969) (xs := []) (ys := [])
    (by decide) (by decide) (M41_337 atoms) (M337_7426 atoms)

private theorem M16198_77146 (atoms : Atoms) : Ideal.Paid params 16198 77146 113454795794 [] :=
  Ideal.Paid.append (o := params) (a := 16198) (b := 35347) (c := 77146)
    (x := 56051066031) (y := 57403729763) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7426_77146 (atoms : Atoms) : Ideal.Paid params 7426 77146 169665479299 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 16198) (c := 77146)
    (x := 56210683505) (y := 113454795794) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M16198_77146 atoms)

private theorem M77146_350057 (atoms : Atoms) : Ideal.Paid params 77146 350057 121602091354 [] :=
  Ideal.Paid.append (o := params) (a := 77146) (b := 168388) (c := 350057)
    (x := 60227760545) (y := 61374330809) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M350057_845623 (atoms : Atoms) : Ideal.Paid params 350057 845623 85495534002 [] :=
  Ideal.Paid.append (o := params) (a := 350057) (b := 764117) (c := 845623)
    (x := 74757619576) (y := 10737914426) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M77146_845623 (atoms : Atoms) : Ideal.Paid params 77146 845623 207097625356 [] :=
  Ideal.Paid.append (o := params) (a := 77146) (b := 350057) (c := 845623)
    (x := 121602091354) (y := 85495534002) (xs := []) (ys := [])
    (by decide) (by decide) (M77146_350057 atoms) (M350057_845623 atoms)

private theorem M7426_845623 (atoms : Atoms) : Ideal.Paid params 7426 845623 376763104655 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 77146) (c := 845623)
    (x := 169665479299) (y := 207097625356) (xs := []) (ys := [])
    (by decide) (by decide) (M7426_77146 atoms) (M77146_845623 atoms)

private theorem M41_845623 (atoms : Atoms) : Ideal.Paid params 41 845623 838949066494 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 7426) (c := 845623)
    (x := 462185961839) (y := 376763104655) (xs := []) (ys := [])
    (by decide) (by decide) (M41_7426 atoms) (M7426_845623 atoms)

private theorem budget : ticks 160732541563 ≤ params.sharpMainLo - ticks 838949066494 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 160732541563 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 838949066494) (amount := 160732541563)
    valid logRange (M41_845623 atoms) budget

end Ideal.G533
