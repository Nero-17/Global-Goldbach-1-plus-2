import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G165 and Blocks.VerifiedGroups.V165. -/
namespace Ideal.G165

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨424824666113796,430347386773275,29,124373⟩
def heads : Array DesignQuote := #[
  ⟨1,4,21955599311618533933,7325938722139105418,6501587991588292362359016⟩,
  ⟨1,5,42536009495101467876,11604210023125853333,6039465315715595111112910⟩,
  ⟨1,6,72886844409616675891,17358244570632749124,5752630551380817506891188⟩,
  ⟨2,5,54747720175166775002,13123236687296428997,5927918462918737153915574⟩,
  ⟨2,6,99766702581333500194,20618623795233043251,5578338593885726948770351⟩,
  ⟨2,7,160899170949361626084,30251944792061630690,5297479553807923877969915⟩,
  ⟨2,8,240837345902283156496,42201825152172215135,5089415700133265123392417⟩,
  ⟨3,8,363361582727218905670,55031759174690407260,5021796456710278041925796⟩,
  ⟨4,8,537701269312279224200,70983141497283319428,5005687654578156035796446⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17954274513,678772752⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16762958645,599833772⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13983377502,435342614⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12593692490,361296499⟩,
  ⟨22,24,8,.progression 5,11998138509,331904060⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 4,10962436865,283699506⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86945727727 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 4,9707734222,228599441⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 3,8712711722,189314639⟩,
  ⟨35,66,8,.progression 3,8427602886,178273743⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 3,7669287657,150574382⟩,
  ⟨70,72,7,.progression 1,7233454804,135594593⟩,
  ⟨72,75,7,.progression 1,7035686864,129114602⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 1,6499336599,112389396⟩,
  ⟨79,80,7,.progression 1,6186347875,103264347⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5767353688,91726605⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68558368065 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 0,5292295562,78684053⟩,
  ⟨84,85,7,.progression 0,10070107354,144206421⟩,
  ⟨85,86,7,.progression 0,9513548724,130688659⟩,
  ⟨86,87,7,.progression 0,4547300657,60512014⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 12,7975162031,97132934⟩,
  ⟨90,91,7,.progression 12,3756528780,43656413⟩,
  ⟨91,92,7,.progression 12,3702285034,42540488⟩,
  ⟨92,93,7,.progression 12,6869681187,74660589⟩,
  ⟨93,94,7,.progression 12,3283764016,34560493⟩,
  ⟨94,95,7,.progression 12,3165028543,32477719⟩,
  ⟨95,96,7,.progression 12,6074337534,60648730⟩,
  ⟨96,97,7,.progression 12,5741538720,55304353⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 12,10619454590,97731910⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81563837508 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 12,2457405345,21714425⟩,
  ⟨129,130,7,.progression 12,6887052203,58990679⟩,
  ⟨130,131,7,.progression 12,6567174154,55171246⟩,
  ⟨131,132,7,.progression 11,2075937680,16877311⟩,
  ⟨132,133,7,.progression 11,4013220241,31931926⟩,
  ⟨133,134,7,.progression 11,5756313107,44570541⟩,
  ⟨134,135,7,.progression 11,3709984996,28165774⟩,
  ⟨135,136,7,.progression 11,1787519697,13294825⟩,
  ⟨136,137,7,.progression 11,6733456137,48588167⟩,
  ⟨137,138,7,.progression 11,1590637428,11185577⟩,
  ⟨138,139,6,.progression 11,4595180744,31819268⟩,
  ⟨139,140,6,.progression 11,4405549419,30060546⟩,
  ⟨140,141,6,.progression 11,4195613663,28210069⟩,
  ⟨141,142,6,.progression 11,4018380746,26726257⟩,
  ⟨142,143,6,.progression 11,3826498579,25202013⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 63092432763 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4875722886,31899952⟩,
  ⟨144,145,6,.progression 11,5803675848,37802321⟩,
  ⟨145,146,6,.progression 10,3302019090,21217833⟩,
  ⟨146,147,6,.progression 10,3189897837,20230461⟩,
  ⟨147,148,6,.progression 10,3048343331,19037299⟩,
  ⟨148,149,6,.progression 10,2906328251,17902690⟩,
  ⟨149,150,6,.progression 10,4656248608,28411167⟩,
  ⟨150,151,6,.progression 10,5328916067,32225740⟩,
  ⟨151,152,6,.progression 10,4222511219,25367281⟩,
  ⟨152,153,6,.progression 10,4059882980,24316702⟩,
  ⟨153,154,6,.progression 10,3100187650,18548267⟩,
  ⟨154,155,6,.progression 10,4436764872,26587856⟩,
  ⟨155,156,6,.progression 10,2848488193,17125492⟩,
  ⟨156,157,6,.progression 10,4736242196,28683646⟩,
  ⟨157,158,6,.progression 10,3246869981,19825591⟩,
  ⟨158,159,6,.progression 10,3749103619,23111692⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 63903496618 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3579474343,22374417⟩,
  ⟨160,161,6,.progression 10,3994553772,25364254⟩,
  ⟨161,162,6,.progression 10,4911568560,31755649⟩,
  ⟨162,163,6,.progression 10,4172908651,27540595⟩,
  ⟨163,192,6,.progression 10,3006614813,20246166⟩,
  ⟨192,193,6,.progression 10,3834461093,26454813⟩,
  ⟨193,194,6,.progression 10,3680759521,26012967⟩,
  ⟨194,195,5,.progression 10,3994784521,28886813⟩,
  ⟨195,196,5,.progression 10,2531123931,18945620⟩,
  ⟨196,197,5,.progression 10,5636693291,43627963⟩,
  ⟨197,198,5,.progression 10,3466343277,27739961⟩,
  ⟨198,199,5,.progression 10,4802161818,39707770⟩,
  ⟨199,200,5,.progression 10,3524217670,30276959⟩,
  ⟨200,201,5,.progression 10,3388411467,30087676⟩,
  ⟨201,202,5,.progression 10,3568496637,32902231⟩,
  ⟨202,256,5,.progression 10,3425114710,32751780⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 61982363709 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4480435500,44493807⟩,
  ⟨257,258,4,.progression 10,3159101965,32540283⟩,
  ⟨258,260,4,.progression 10,4107565983,44268799⟩,
  ⟨260,261,4,.progression 10,4455224029,50100203⟩,
  ⟨261,262,4,.progression 10,3264246005,38283573⟩,
  ⟨262,264,4,.progression 10,3362925945,41222266⟩,
  ⟨264,265,4,.progression 10,5302248251,67748018⟩,
  ⟨265,266,4,.progression 10,3306749687,44224940⟩,
  ⟨266,267,4,.progression 10,3804031989,53141532⟩,
  ⟨267,269,4,.progression 10,3036847854,44364184⟩,
  ⟨269,270,2,.progression 10,4089062533,62231389⟩,
  ⟨270,271,3,.progression 9,4088229531,65339957⟩,
  ⟨271,273,3,.progression 9,3923376010,65326936⟩,
  ⟨273,274,3,.progression 9,4088050040,71290343⟩,
  ⟨274,275,3,.progression 9,3750203853,68377386⟩,
  ⟨275,277,3,.progression 9,3752379358,71438823⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 62835070972 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.geometry,3739936419,73096889⟩,
  ⟨278,279,1,.geometry,3725058472,69027156⟩,
  ⟨279,281,1,.geometry,4106754655,71907558⟩,
  ⟨281,282,1,.geometry,3415653610,56790522⟩,
  ⟨282,283,1,.geometry,4023001719,63251911⟩,
  ⟨283,284,1,.geometry,3739072086,55737064⟩,
  ⟨284,286,1,.geometry,3823072090,54077987⟩,
  ⟨286,287,1,.geometry,4213895891,56269030⟩,
  ⟨287,288,1,.geometry,3611195543,45523094⟩,
  ⟨288,290,1,.geometry,4080231598,48698584⟩,
  ⟨290,291,1,.geometry,3233805847,36528644⟩,
  ⟨291,320,1,.geometry,4328230726,46201893⟩,
  ⟨320,322,0,.geometry,3606222058,36352238⟩,
  ⟨322,323,0,.geometry,3631824716,34762162⟩,
  ⟨323,325,0,.geometry,4305490928,39025362⟩,
  ⟨325,326,0,.geometry,4192758801,35867914⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 62599323167 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,0,.geometry,3943194467,31948845⟩,
  ⟨327,328,0,.geometry,3709323438,28468109⟩,
  ⟨328,330,0,.geometry,3768631651,27394143⟩,
  ⟨330,331,0,.geometry,3812871643,26193435⟩,
  ⟨331,332,0,.geometry,3719735261,24140158⟩,
  ⟨332,334,0,.geometry,4249705962,26092192⟩,
  ⟨334,335,0,.geometry,3962624420,22996880⟩,
  ⟨335,336,0,.geometry,3862058003,21167560⟩,
  ⟨336,340,0,.geometry,3763145292,19460622⟩,
  ⟨340,341,0,.geometry,4301371511,21016936⟩,
  ⟨341,345,0,.geometry,4135741839,19065141⟩,
  ⟨345,349,12,.geometry,3719460512,16212223⟩,
  ⟨349,352,12,.geometry,4028999102,16648763⟩,
  ⟨352,384,12,.geometry,4085368518,15998344⟩,
  ⟨384,389,12,.geometry,3737780372,13817865⟩,
  ⟨389,394,12,.geometry,4120151015,14445550⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 63265229772 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,12,.geometry,4180120068,13837313⟩,
  ⟨398,402,12,.geometry,4197746319,13140997⟩,
  ⟨402,407,12,.geometry,4133601012,12221566⟩,
  ⟨407,411,12,.geometry,3835141919,10734574⟩,
  ⟨411,418,12,.geometry,4111548763,10860959⟩,
  ⟨418,452,12,.geometry,3922039506,9797596⟩,
  ⟨452,458,12,.geometry,4348966425,10246431⟩,
  ⟨458,463,12,.geometry,3944578517,8765610⟩,
  ⟨463,470,12,.geometry,4049921996,8491799⟩,
  ⟨470,475,12,.geometry,4575317286,9035578⟩,
  ⟨475,482,12,.geometry,4141931239,7707160⟩,
  ⟨482,516,12,.geometry,4239452820,7424699⟩,
  ⟨516,522,12,.geometry,4159912432,6864701⟩,
  ⟨522,528,12,.geometry,4222364142,6559959⟩,
  ⟨528,533,12,.geometry,4680188562,6831717⟩,
  ⟨533,540,12,.geometry,4144997754,5687298⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 67036036717 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,4276981982,5517050⟩,
  ⟨546,581,12,.geometry,4517714824,5471826⟩,
  ⟨581,589,12,.geometry,4562937448,5187023⟩,
  ⟨589,596,12,.geometry,4506855290,4804429⟩,
  ⟨596,604,12,.geometry,4728298270,4724697⟩,
  ⟨604,611,11,.geometry,4683407602,4409656⟩,
  ⟨611,647,11,.geometry,4517747073,4009262⟩,
  ⟨647,654,11,.geometry,4626044661,3872985⟩,
  ⟨654,662,11,.geometry,4580465065,3617283⟩,
  ⟨662,674,11,.geometry,4895663169,3641386⟩,
  ⟨674,709,11,.geometry,2656478693,1883310⟩,
  ⟨709,716,11,.off,2086328392,0⟩,
  ⟨716,728,11,.off,4895020553,0⟩,
  ⟨728,769,11,.off,4843218116,0⟩,
  ⟨769,782,11,.off,4814711926,0⟩,
  ⟨782,795,11,.off,5064838970,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 70303850941 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,11,.off,4953185945,0⟩,
  ⟨837,852,11,.off,5021712635,0⟩,
  ⟨852,866,11,.off,5081654007,0⟩,
  ⟨866,910,11,.off,5113738401,0⟩,
  ⟨910,924,11,.off,5152097295,0⟩,
  ⟨924,964,11,.off,4309497431,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 124373 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 124373 29631885714 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 150122205573 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68558368065) (y := 81563837508) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 237067933300 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86945727727) (y := 150122205573) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 125885860327 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 63903496618) (y := 61982363709) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 188978293090 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 63092432763) (y := 125885860327) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 426046226390 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 237067933300) (y := 188978293090) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 125864552939 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 62599323167) (y := 63265229772) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 188699623911 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 62835070972) (y := 125864552939) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_124373 (atoms : Atoms) : Ideal.Paid params 45110 124373 99935736655 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 124373)
    (x := 70303850941) (y := 29631885714) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_124373 (atoms : Atoms) : Ideal.Paid params 20670 124373 166971773372 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 124373)
    (x := 67036036717) (y := 99935736655) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_124373 atoms)

private theorem M1996_124373 (atoms : Atoms) : Ideal.Paid params 1996 124373 355671397283 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 124373)
    (x := 188699623911) (y := 166971773372) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_124373 atoms)

private theorem M29_124373 (atoms : Atoms) : Ideal.Paid params 29 124373 781717623673 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 124373)
    (x := 426046226390) (y := 355671397283) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_124373 atoms)

private theorem budget : ticks 218096728113 ≤ params.sharpMainLo - ticks 781717623673 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 218096728113 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 781717623673) (amount := 218096728113)
    valid logRange (M29_124373 atoms) budget

end Ideal.G165
