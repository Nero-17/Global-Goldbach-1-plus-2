import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G254 and Blocks.VerifiedGroups.V254. -/
namespace Ideal.G254

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1244580842783448,1258271232054065,29,183021⟩
def heads : Array DesignQuote := #[
  ⟨1,4,12827382697485518026,4280126333613295840,6501587704715365652904644⟩,
  ⟨1,5,24851323683998718602,6779675176733921363,6039465049233146035418775⟩,
  ⟨2,5,31985922765136185399,7667155440134053571,5927918201358127507060117⟩,
  ⟨2,6,58287908365960124459,12046280758826003398,5578338347749810511936108⟩,
  ⟨2,7,94004068180794265313,17674478378616715250,5297479320064496003033058⟩,
  ⟨2,8,140707309491517922308,24656108931745776018,5089415475570346183091340⟩,
  ⟨3,8,212291155069745652728,32151904426506204138,5021796235130957922055741⟩,
  ⟨4,8,314147788225874074912,41471383352822993307,5005687433709612916776674⟩,
  ⟨5,8,426211190178820681675,50500014197036795151,5000934016896757013579572⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17919497284,657154403⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16729164761,577971231⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13950661100,413717909⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,7,.progression 5,12560650286,342485982⟩,
  ⟨22,24,7,.progression 5,11964946154,314204553⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 4,10928964912,267889954⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86627308529 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9673886218,215516897⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8678529512,178496862⟩,
  ⟨35,66,7,.progression 3,8393314142,168190371⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 3,7634708393,142118665⟩,
  ⟨70,72,7,.progression 3,7199822622,128265773⟩,
  ⟨72,75,7,.progression 3,7002649199,122288177⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 2,6467909097,106104489⟩,
  ⟨79,80,7,.progression 2,6155855409,97110376⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5738106645,85650754⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68188523601 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5264453061,73513684⟩,
  ⟨84,85,7,.progression 1,10015933546,134800673⟩,
  ⟨85,86,7,.progression 1,9461003324,122243142⟩,
  ⟨86,87,6,.progression 1,4521472100,56632494⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,6,.progression 0,7922878997,89688833⟩,
  ⟨90,91,6,.progression 0,3730246649,40396987⟩,
  ⟨91,92,6,.progression 0,3675966547,39386302⟩,
  ⟨92,93,6,.progression 0,6816690728,69335757⟩,
  ⟨93,94,6,.progression 0,3257161712,32159896⟩,
  ⟨94,95,6,.progression 0,3138337957,30274233⟩,
  ⟨95,96,6,.progression 12,6020758478,56214007⟩,
  ⟨96,97,6,.progression 12,5687692936,50828054⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10511011504,88662741⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80907744342 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2430109167,19418355⟩,
  ⟨129,130,6,.progression 12,6804676745,52026376⟩,
  ⟨130,131,6,.progression 12,6484457234,48153728⟩,
  ⟨131,132,6,.progression 12,2048238264,14752884⟩,
  ⟨132,133,6,.progression 12,3957656818,27992035⟩,
  ⟨133,134,6,.progression 12,5672644281,39225486⟩,
  ⟨134,135,6,.progression 12,3654042321,24865541⟩,
  ⟨135,136,6,.progression 12,1759458852,11778876⟩,
  ⟨136,137,6,.progression 11,6620632767,43157161⟩,
  ⟨137,138,6,.progression 11,1562294688,9814985⟩,
  ⟨138,139,6,.progression 11,4509941611,27681725⟩,
  ⟨139,140,6,.progression 11,4322703887,25894577⟩,
  ⟨140,141,6,.progression 11,4115411626,24011141⟩,
  ⟨141,142,6,.progression 11,3940404200,22498120⟩,
  ⟨142,143,6,.progression 11,3750924872,20940725⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62045809048 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4777782623,26177153⟩,
  ⟨144,145,6,.progression 11,5684871389,30593347⟩,
  ⟨145,146,6,.progression 11,3232970597,17110471⟩,
  ⟨146,147,6,.progression 11,3122234081,16374744⟩,
  ⟨147,148,6,.progression 11,2982422857,15486178⟩,
  ⟨148,149,6,.progression 11,2842149716,14641870⟩,
  ⟨149,150,5,.progression 11,4550464249,23342326⟩,
  ⟨150,151,5,.progression 10,5201440239,26560877⟩,
  ⟨151,152,5,.progression 10,4115806018,20607722⟩,
  ⟨152,153,5,.progression 10,3952805606,19526764⟩,
  ⟨153,154,5,.progression 10,3014172035,14687414⟩,
  ⟨154,155,5,.progression 10,4307203820,20752643⟩,
  ⟨155,156,5,.progression 10,2761825699,13211795⟩,
  ⟨156,157,5,.progression 10,4583895443,21778464⟩,
  ⟨157,158,5,.progression 10,3137654340,14860915⟩,
  ⟨158,159,5,.progression 10,3617597259,17117509⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62198126163 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3447427645,16336045⟩,
  ⟨160,161,5,.progression 10,3839890945,18269740⟩,
  ⟨161,162,5,.progression 10,4711926759,22569552⟩,
  ⟨162,163,5,.progression 10,3994734676,19316722⟩,
  ⟨163,192,5,.progression 10,2872505939,14039138⟩,
  ⟨192,193,5,.progression 10,3654938175,18120597⟩,
  ⟨193,194,5,.progression 10,3500578134,17624885⟩,
  ⟨194,195,5,.progression 10,3796959164,19398818⟩,
  ⟨195,196,5,.progression 10,2404278235,12571690⟩,
  ⟨196,197,5,.progression 10,5350974586,28650877⟩,
  ⟨197,198,5,.progression 10,3288645743,18047586⟩,
  ⟨198,199,5,.progression 10,4553260768,25619797⟩,
  ⟨199,200,5,.progression 10,3339187584,19363480⟩,
  ⟨200,201,5,.progression 10,3208517650,19109796⟩,
  ⟨201,202,5,.progression 10,3376606580,20747637⟩,
  ⟨202,256,5,.progression 10,3238626342,20522298⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 58889367583 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4233282844,27713045⟩,
  ⟨257,258,4,.progression 10,2983166297,20163828⟩,
  ⟨258,260,4,.progression 10,3877586932,27277565⟩,
  ⟨260,261,4,.progression 10,4204492303,30723365⟩,
  ⟨261,262,4,.progression 10,3079574816,23376013⟩,
  ⟨262,264,4,.progression 10,3171589229,25066999⟩,
  ⟨264,265,4,.progression 10,4998909434,41052394⟩,
  ⟨265,266,4,.progression 10,3116388009,26704210⟩,
  ⟨266,267,4,.progression 10,3583691232,31990533⟩,
  ⟨267,269,4,.progression 10,2859793208,26630766⟩,
  ⟨269,270,4,.progression 10,3850751130,37268209⟩,
  ⟨270,271,3,.progression 10,3856591740,39047805⟩,
  ⟨271,273,3,.progression 10,3701429512,39070530⟩,
  ⟨273,274,3,.progression 10,3857211785,42670439⟩,
  ⟨274,275,3,.progression 10,3538828149,40954042⟩,
  ⟨275,277,3,.progression 10,3541266211,42811967⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 58977074541 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 10,3529942965,44696529⟩,
  ⟨278,279,3,.progression 9,3519214550,46521890⟩,
  ⟨279,281,3,.progression 9,3884059372,53682986⟩,
  ⟨281,282,3,.progression 9,3233770845,46550859⟩,
  ⟨282,283,3,.progression 9,3813169123,57353772⟩,
  ⟨283,284,2,.progression 9,3539987414,55639386⟩,
  ⟨284,286,2,.geometry,3613476871,55799876⟩,
  ⟨286,287,2,.geometry,3975306231,58060684⟩,
  ⟨287,288,2,.geometry,3400021729,46972588⟩,
  ⟨288,290,2,.geometry,3834190210,50249187⟩,
  ⟨290,291,2,.geometry,3032681508,37691745⟩,
  ⟨291,320,1,.geometry,4048577958,47672997⟩,
  ⟨320,322,1,.geometry,3366804273,37509721⟩,
  ⟨322,323,1,.geometry,3391427459,35869015⟩,
  ⟨323,325,1,.geometry,4021429544,40267958⟩,
  ⟨325,326,1,.geometry,3917125667,37009974⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 58872734886 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3684871262,32966117⟩,
  ⟨327,328,1,.geometry,3467194999,29374552⟩,
  ⟨328,330,1,.geometry,3523547228,28266389⟩,
  ⟨330,331,1,.geometry,3565901290,27027448⟩,
  ⟨331,332,1,.geometry,3479799361,24908794⟩,
  ⟨332,334,1,.geometry,3976730530,26922980⟩,
  ⟨334,335,0,.geometry,3708155584,23729110⟩,
  ⟨335,336,0,.geometry,3602778683,21841543⟩,
  ⟨336,340,0,.geometry,3499015562,20080254⟩,
  ⟨340,341,0,.geometry,3986282716,21686121⟩,
  ⟨341,345,0,.geometry,3819435212,19672178⟩,
  ⟨345,349,0,.geometry,3434839537,16728421⟩,
  ⟨349,352,0,.geometry,3723757149,17178860⟩,
  ⟨352,384,0,.geometry,3779091805,16507730⟩,
  ⟨384,389,0,.geometry,3460843971,14257823⟩,
  ⟨389,394,0,.geometry,3818320357,14905492⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 58886619058 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3877798951,14277887⟩,
  ⟨398,402,0,.geometry,3898078913,13559398⟩,
  ⟨402,407,0,.geometry,3842591628,12610692⟩,
  ⟨407,411,0,.geometry,3568878839,11076352⟩,
  ⟨411,418,0,.geometry,3830445090,11206760⟩,
  ⟨418,452,12,.geometry,3650152158,10109538⟩,
  ⟨452,458,12,.geometry,4033817373,10572661⟩,
  ⟨458,463,12,.geometry,3646001633,9044691⟩,
  ⟨463,470,12,.geometry,3730046952,8762160⟩,
  ⟨470,475,12,.geometry,4198022994,9323248⟩,
  ⟨475,482,12,.geometry,3785706961,7952534⟩,
  ⟨482,516,12,.geometry,3859190950,7661077⟩,
  ⟨516,522,12,.geometry,3771381585,7083248⟩,
  ⟨522,528,12,.geometry,3811818485,6768801⟩,
  ⟨528,533,12,.geometry,4206214409,7049207⟩,
  ⟨533,540,12,.geometry,3708280069,5868352⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 61571353596 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3808620105,5692681⟩,
  ⟨546,581,12,.geometry,4003565014,5646013⟩,
  ⟨581,589,12,.geometry,4023592737,5352140⟩,
  ⟨589,596,12,.geometry,3953798714,4957363⟩,
  ⟨596,604,12,.geometry,4126310463,4875089⟩,
  ⟨604,611,12,.geometry,4084163895,4550015⟩,
  ⟨611,647,12,.geometry,3947278328,4136871⟩,
  ⟨647,654,12,.geometry,4049730493,3996252⟩,
  ⟨654,662,12,.geometry,4017779585,3732407⟩,
  ⟨662,674,12,.geometry,4303169003,3757272⟩,
  ⟨674,716,12,.geometry,4178675884,3427392⟩,
  ⟨716,728,12,.geometry,4321223113,3327553⟩,
  ⟨728,769,12,.geometry,4284960369,3098789⟩,
  ⟨769,782,12,.geometry,4269555625,2895123⟩,
  ⟨782,795,12,.geometry,4501840699,2862514⟩,
  ⟨795,837,11,.geometry,4403094404,2630846⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 66342296751 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,11,.geometry,4442217224,2504014⟩,
  ⟨852,864,11,.geometry,3948677080,2105112⟩,
  ⟨864,866,11,.off,523428998,0⟩,
  ⟨866,910,11,.off,4477534780,0⟩,
  ⟨910,924,11,.off,4487248512,0⟩,
  ⟨924,968,11,.off,4663127296,0⟩,
  ⟨968,981,11,.off,4604507016,0⟩,
  ⟨981,1024,11,.off,4704502567,0⟩,
  ⟨1024,1037,11,.off,4587266331,0⟩,
  ⟨1037,1051,11,.off,4859209399,0⟩,
  ⟨1051,1097,11,.off,4699416096,0⟩,
  ⟨1097,1155,11,.off,4713781719,0⟩,
  ⟨1155,1182,11,.off,4924561569,0⟩,
  ⟨1182,1229,11,.off,3481965810,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 183021 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 183021 59122053523 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149096267943 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68188523601) (y := 80907744342) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235723576472 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86627308529) (y := 149096267943) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 121087493746 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62198126163) (y := 58889367583) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 183133302794 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62045809048) (y := 121087493746) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 418856879266 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235723576472) (y := 183133302794) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 117759353944 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 58872734886) (y := 58886619058) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 176736428485 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 58977074541) (y := 117759353944) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_183021 (atoms : Atoms) : Ideal.Paid params 45110 183021 125464350274 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 98458) (c := 183021)
    (x := 66342296751) (y := 59122053523) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_183021 (atoms : Atoms) : Ideal.Paid params 20670 183021 187035703870 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 183021)
    (x := 61571353596) (y := 125464350274) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_183021 atoms)

private theorem M1996_183021 (atoms : Atoms) : Ideal.Paid params 1996 183021 363772132355 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 183021)
    (x := 176736428485) (y := 187035703870) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_183021 atoms)

private theorem M29_183021 (atoms : Atoms) : Ideal.Paid params 29 183021 782629011621 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 183021)
    (x := 418856879266) (y := 363772132355) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_183021 atoms)

private theorem budget : ticks 217262320859 ≤ params.sharpMainLo - ticks 782629011621 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 217262320859 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 782629011621) (amount := 217262320859)
    valid logRange (M29_183021 atoms) budget

end Ideal.G254
