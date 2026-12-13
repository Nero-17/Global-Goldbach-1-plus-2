import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G170 and Blocks.VerifiedGroups.V170. -/
namespace Ideal.G170

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨450278500000000,456132120500000,29,138166⟩
def heads : Array DesignQuote := #[
  ⟨1,4,21326005959705670802,7115862523420743190,6501587971802053198557469⟩,
  ⟨1,5,41316257545371721366,11271451529880363556,6039465297335730789836472⟩,
  ⟨1,6,70796759543536118664,16860485283512010273,5752630533873875501664819⟩,
  ⟨2,5,53177788799889477104,12746919087230071461,5927918444878342622214163⟩,
  ⟨2,6,96905818693726060456,20027370950513400738,5578338576909206489754961⟩,
  ⟨2,7,156285268126778994887,29384450016743826821,5297479537686139853420217⟩,
  ⟨2,8,233931156153108504348,40991659555215565219,5089415684644680430371461⟩,
  ⟨3,8,352941923094257928234,53453686627991893214,5021796441427478539257342⟩,
  ⟨4,8,522282295775025825211,68947652380540777389,5005687639344380342702037⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17952071631,677281688⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16760741012,598325865⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13981120981,434263433⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12591413497,360198808⟩,
  ⟨22,24,8,.progression 5,11995849160,330797825⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 4,10960128232,282963056⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86925155188 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 4,9705399651,227848356⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 2,8710354101,188818749⟩,
  ⟨35,66,8,.progression 3,8425237917,177809887⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 3,7666902650,150103291⟩,
  ⟨70,72,7,.progression 1,7231749729,135190949⟩,
  ⟨72,75,7,.progression 1,7033977086,128709045⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 1,6497613811,111978467⟩,
  ⟨79,80,7,.progression 1,6184616955,102850057⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5765611139,91307540⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68536079380 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 0,5290538941,78429855⟩,
  ⟨84,85,7,.progression 0,10066577705,143693727⟩,
  ⟨85,86,7,.progression 0,9510000572,130171103⟩,
  ⟨86,87,7,.progression 0,4545519205,60251303⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 12,7971555956,96840938⟩,
  ⟨90,91,7,.progression 12,3754716044,43508904⟩,
  ⟨91,92,7,.progression 12,3700469791,42392603⟩,
  ⟨92,93,7,.progression 12,6866026320,74361012⟩,
  ⟨93,94,7,.progression 12,3281929197,34409558⟩,
  ⟨94,95,7,.progression 12,3163187635,32325841⟩,
  ⟨95,96,7,.progression 12,6070642070,60342857⟩,
  ⟨96,97,7,.progression 12,5737824859,54995613⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 12,10611975035,97106390⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81519793034 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 12,2455522668,21556060⟩,
  ⟨129,130,7,.progression 12,6881370589,58510336⟩,
  ⟨130,131,7,.progression 12,6561468988,54687233⟩,
  ⟨131,132,7,.progression 11,2074027191,16786930⟩,
  ⟨132,133,7,.progression 11,4009387911,31750106⟩,
  ⟨133,134,7,.progression 11,5750542287,44295723⟩,
  ⟨134,135,7,.progression 11,3706126508,27981510⟩,
  ⟨135,136,7,.progression 11,1785584280,13202116⟩,
  ⟨136,137,7,.progression 11,6725674464,48213579⟩,
  ⟨137,138,7,.progression 11,1588682568,11091045⟩,
  ⟨138,139,7,.progression 11,4589361681,31533892⟩,
  ⟨139,140,6,.progression 11,4401346741,29773210⟩,
  ⟨140,141,6,.progression 11,4191392395,27920460⟩,
  ⟨141,142,6,.progression 11,4014142992,26434633⟩,
  ⟨142,143,6,.progression 11,3822242134,24908103⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 63025518333 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4870024457,31505238⟩,
  ⟨144,145,6,.progression 11,5796521549,37305102⟩,
  ⟨145,146,6,.progression 10,3297706129,21029261⟩,
  ⟨146,147,6,.progression 10,3185571493,20040799⟩,
  ⟨147,148,6,.progression 10,3043999458,18846207⟩,
  ⟨148,149,6,.progression 10,2901965897,17710089⟩,
  ⟨149,150,6,.progression 10,4648952431,28088078⟩,
  ⟨150,151,6,.progression 10,5320123782,31835022⟩,
  ⟨151,152,6,.progression 10,4215151529,25039004⟩,
  ⟨152,153,6,.progression 10,4052497621,23986330⟩,
  ⟨153,154,6,.progression 10,3094254966,18281975⟩,
  ⟨154,155,6,.progression 10,4427828765,26185389⟩,
  ⟨155,156,6,.progression 10,2842510893,16855556⟩,
  ⟨156,157,6,.progression 10,4725734509,28207380⟩,
  ⟨157,158,6,.progression 10,3239337141,19483167⟩,
  ⟨158,159,6,.progression 10,3740033340,22698261⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 63789310818 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3570366796,21957938⟩,
  ⟨160,161,6,.progression 10,3983886341,24874930⟩,
  ⟨161,162,6,.progression 10,4897798832,31122064⟩,
  ⟨162,163,6,.progression 10,4160619605,26973377⟩,
  ⟨163,192,6,.progression 10,2997365033,19818054⟩,
  ⟨192,193,6,.progression 10,3822079007,25879984⟩,
  ⟨193,194,6,.progression 10,3668332020,25434423⟩,
  ⟨194,195,5,.progression 10,3985034401,28232406⟩,
  ⟨195,196,5,.progression 10,2524594497,18505997⟩,
  ⟨196,197,5,.progression 10,5621394772,42594961⟩,
  ⟨197,198,5,.progression 10,3456469704,27071457⟩,
  ⟨198,199,5,.progression 10,4787846905,38736092⟩,
  ⟨199,200,5,.progression 10,3513159955,29524233⟩,
  ⟨200,201,5,.progression 10,3377314849,29330508⟩,
  ⟨201,202,5,.progression 10,3556242696,32063903⟩,
  ⟨202,256,5,.progression 10,3412815544,31908286⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 61789349570 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4463600992,43336402⟩,
  ⟨257,258,5,.progression 10,3150385862,31686652⟩,
  ⟨258,260,4,.progression 10,4096431258,43096877⟩,
  ⟨260,261,4,.progression 10,4442555255,48763741⟩,
  ⟨261,262,4,.progression 10,3254521097,37255366⟩,
  ⟨262,264,4,.progression 10,3352411427,40108002⟩,
  ⟨264,265,4,.progression 10,5284910700,65906763⟩,
  ⟨265,266,4,.progression 10,3295397117,43016498⟩,
  ⟨266,267,4,.progression 10,3790357023,51682702⟩,
  ⟨267,269,4,.progression 10,3025407797,43141072⟩,
  ⟨269,270,4,.progression 10,4074636386,60509625⟩,
  ⟨270,271,3,.progression 10,4078022122,63548281⟩,
  ⟨271,273,3,.progression 9,3913130829,63561916⟩,
  ⟨273,274,3,.progression 9,4076827303,69352700⟩,
  ⟨274,275,3,.progression 9,3739406358,66509313⟩,
  ⟨275,277,3,.progression 9,3741069698,69478275⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 62620025409 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 9,3728108461,72489391⟩,
  ⟨278,279,1,.geometry,3714577431,69146360⟩,
  ⟨279,281,1,.geometry,4094610061,72031736⟩,
  ⟨281,282,1,.geometry,3405088034,56888595⟩,
  ⟨282,283,1,.geometry,4009944681,63361141⟩,
  ⟨283,284,1,.geometry,3726374152,55833317⟩,
  ⟨284,286,1,.geometry,3809503951,54171375⟩,
  ⟨286,287,1,.geometry,4198207811,56366201⟩,
  ⟨287,288,1,.geometry,3597101814,45601709⟩,
  ⟨288,290,1,.geometry,4063587381,48782682⟩,
  ⟨290,291,1,.geometry,3220022051,36591725⟩,
  ⟨291,320,1,.geometry,4308942470,46281679⟩,
  ⟨320,322,1,.geometry,3594107423,36415015⟩,
  ⟨322,323,0,.geometry,3621211037,34822193⟩,
  ⟨323,325,0,.geometry,4292296667,39092755⟩,
  ⟨325,326,0,.geometry,4179253182,35929855⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 62386742336 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,0,.geometry,3929890833,32004017⟩,
  ⟨327,328,0,.geometry,3696224208,28517270⟩,
  ⟨328,330,0,.geometry,3754707603,27441449⟩,
  ⟨330,331,0,.geometry,3798114787,26238668⟩,
  ⟨331,332,0,.geometry,3704659146,24181845⟩,
  ⟨332,334,0,.geometry,4231701027,26137250⟩,
  ⟨334,335,0,.geometry,3945073155,23036592⟩,
  ⟨335,336,0,.geometry,3844174948,21204114⟩,
  ⟨336,340,0,.geometry,3744927695,19494227⟩,
  ⟨340,341,0,.geometry,4279639157,21053230⟩,
  ⟨341,345,0,.geometry,4113925489,19098064⟩,
  ⟨345,349,12,.geometry,3708185498,16240219⟩,
  ⟨349,352,12,.geometry,4016208219,16677513⟩,
  ⟨352,384,12,.geometry,4071787871,16025971⟩,
  ⟨384,389,12,.geometry,3724734443,13841726⟩,
  ⟨389,394,12,.geometry,4105119332,14470495⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 63014736061 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,12,.geometry,4164128529,13861207⟩,
  ⟨398,402,12,.geometry,4180939885,13163689⟩,
  ⟨402,407,12,.geometry,4116273782,12242670⟩,
  ⟨407,411,12,.geometry,3818352401,10753110⟩,
  ⟨411,418,12,.geometry,4092716693,10879714⟩,
  ⟨418,452,12,.geometry,3903286849,9814513⟩,
  ⟨452,458,12,.geometry,4327229916,10264123⟩,
  ⟨458,463,12,.geometry,3923985026,8780746⟩,
  ⟨463,470,12,.geometry,4027859525,8506462⟩,
  ⟨470,475,12,.geometry,4549294486,9051179⟩,
  ⟨475,482,12,.geometry,4117361683,7720467⟩,
  ⟨482,516,12,.geometry,4213225339,7437518⟩,
  ⟨516,522,12,.geometry,4133114622,6876553⟩,
  ⟨522,528,12,.geometry,4194047923,6571285⟩,
  ⟨528,533,12,.geometry,4647497543,6843512⟩,
  ⟨533,540,12,.geometry,4114876394,5697117⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 66672654461 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,4244678054,5526575⟩,
  ⟨546,581,12,.geometry,4482252804,5481272⟩,
  ⟨581,589,12,.geometry,4525737681,5195977⟩,
  ⟨589,596,12,.geometry,4468709786,4812722⟩,
  ⟨596,604,12,.geometry,4686777874,4732853⟩,
  ⟨604,611,11,.geometry,4659634573,4417267⟩,
  ⟨611,647,11,.geometry,4493786363,4016181⟩,
  ⟨647,654,11,.geometry,4600445278,3879669⟩,
  ⟨654,662,11,.geometry,4554035531,3623525⟩,
  ⟨662,674,11,.geometry,4866199772,3647670⟩,
  ⟨674,715,11,.geometry,4528259751,3199743⟩,
  ⟨715,716,11,.off,185699532,0⟩,
  ⟨716,728,11,.off,4863016163,0⟩,
  ⟨728,769,11,.off,4810255327,0⟩,
  ⟨769,782,11,.off,4780596179,0⟩,
  ⟨782,795,11,.off,5027510530,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 69826128652 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,11,.off,4915244948,0⟩,
  ⟨837,852,11,.off,4981743589,0⟩,
  ⟨852,866,11,.off,5039641372,0⟩,
  ⟨866,910,11,.off,5069858068,0⟩,
  ⟨910,924,11,.off,5106241243,0⟩,
  ⟨924,968,11,.off,5333458131,0⟩,
  ⟨968,981,11,.off,5294223449,0⟩,
  ⟨981,994,11,.off,5134663876,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 138166 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 138166 40875074676 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 150055872414 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68536079380) (y := 81519793034) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 236981027602 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86925155188) (y := 150055872414) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 125578660388 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 63789310818) (y := 61789349570) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 188604178721 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 63025518333) (y := 125578660388) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 425585206323 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 236981027602) (y := 188604178721) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 125401478397 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 62386742336) (y := 63014736061) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 188021503806 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 62620025409) (y := 125401478397) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_138166 (atoms : Atoms) : Ideal.Paid params 45110 138166 110701203328 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 138166)
    (x := 69826128652) (y := 40875074676) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_138166 (atoms : Atoms) : Ideal.Paid params 20670 138166 177373857789 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 138166)
    (x := 66672654461) (y := 110701203328) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_138166 atoms)

private theorem M1996_138166 (atoms : Atoms) : Ideal.Paid params 1996 138166 365395361595 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 138166)
    (x := 188021503806) (y := 177373857789) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_138166 atoms)

private theorem M29_138166 (atoms : Atoms) : Ideal.Paid params 29 138166 790980567918 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 138166)
    (x := 425585206323) (y := 365395361595) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_138166 atoms)

private theorem budget : ticks 208839088463 ≤ params.sharpMainLo - ticks 790980567918 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 208839088463 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 790980567918) (amount := 208839088463)
    valid logRange (M29_138166 atoms) budget

end Ideal.G170
