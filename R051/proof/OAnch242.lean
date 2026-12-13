import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G242 and Blocks.VerifiedGroups.V242. -/
namespace Ideal.G242

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1091463569938614,1103469669207938,29,183021⟩
def heads : Array DesignQuote := #[
  ⟨1,4,13697617795109455203,4570498036542559692,6501587732064319485384325⟩,
  ⟨1,5,26537286644093235061,7239620905652059775,6039465074638179129805538⟩,
  ⟨1,6,45472509363563274080,10829441213881353706,5752630321752988564273876⟩,
  ⟨2,5,34155910555914436768,8187309474908915984,5927918226293938354321003⟩,
  ⟨2,6,62242274391444535345,12863522771154969921,5578338371215112352579290⟩,
  ⟨2,7,100381488768465037590,18873547748340855500,5297479342348363257162872⟩,
  ⟨2,8,150253170224861702166,26328825057411262012,5089415496978992070423049⟩,
  ⟨3,8,226693401444056230589,34333149210667063306,5021796256255163212881626⟩,
  ⟨4,8,335460183445144481395,44284878859350611367,5005687454766056472103793⟩,
  ⟨5,8,455126180164968855302,53926028753005840852,5000934037933205302693941⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,9,.progression 6,17923501297,659215382⟩,
  ⟨10,11,10,.geometry,0,0⟩,
  ⟨11,12,9,.progression 6,16733193603,580055489⟩,
  ⟨12,13,10,.geometry,0,0⟩,
  ⟨13,14,10,.geometry,0,0⟩,
  ⟨14,15,10,.geometry,0,0⟩,
  ⟨15,16,10,.geometry,0,0⟩,
  ⟨16,17,10,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13953780108,415863727⟩,
  ⟨18,19,10,.geometry,0,0⟩,
  ⟨19,20,10,.geometry,0,0⟩,
  ⟨20,22,8,.progression 6,12563800354,344667492⟩,
  ⟨22,24,8,.progression 6,11968110536,316402537⟩,
  ⟨24,25,10,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10932155950,269441035⟩,
  ⟨27,28,10,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86660187510 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,10,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9677113107,217097659⟩,
  ⟨31,32,10,.geometry,0,0⟩,
  ⟨32,33,10,.geometry,0,0⟩,
  ⟨33,35,8,.progression 4,8681788262,179638448⟩,
  ⟨35,66,8,.progression 4,8396583048,169252217⟩,
  ⟨66,67,10,.geometry,0,0⟩,
  ⟨67,70,8,.progression 4,7638004996,143196224⟩,
  ⟨70,72,8,.progression 4,7203136090,129352978⟩,
  ⟨72,75,8,.progression 3,7005971051,123241167⟩,
  ⟨75,76,10,.geometry,0,0⟩,
  ⟨76,79,8,.progression 3,6471254145,106773168⟩,
  ⟨79,80,8,.progression 3,6159214955,97784309⟩,
  ⟨80,81,10,.geometry,0,0⟩,
  ⟨81,82,8,.progression 1,5741486923,86229994⟩,
  ⟨82,83,10,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68227118741 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,8,.progression 1,5267858429,74100984⟩,
  ⟨84,85,8,.progression 1,10022773537,135984678⟩,
  ⟨85,86,7,.progression 1,9467009814,123437794⟩,
  ⟨86,87,7,.progression 0,4523934458,57092433⟩,
  ⟨87,88,10,.geometry,0,0⟩,
  ⟨88,89,10,.geometry,0,0⟩,
  ⟨89,90,7,.progression 0,7927863383,90425187⟩,
  ⟨90,91,7,.progression 0,3732752248,40768699⟩,
  ⟨91,92,7,.progression 0,3678475612,39758896⟩,
  ⟨92,93,7,.progression 0,6821742557,70089854⟩,
  ⟨93,94,7,.progression 0,3259697834,32539627⟩,
  ⟨94,95,7,.progression 13,3140882496,30485629⟩,
  ⟨95,96,7,.progression 13,6025866420,56636790⟩,
  ⟨96,97,7,.progression 13,5692826307,51254801⟩,
  ⟨97,98,10,.geometry,0,0⟩,
  ⟨98,99,7,.progression 13,10521349892,89527347⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80975135706 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,10,.geometry,0,0⟩,
  ⟨128,129,7,.progression 13,2432711439,19637250⟩,
  ⟨129,130,7,.progression 13,6812529983,52690316⟩,
  ⟨130,131,7,.progression 13,6492343025,48822741⟩,
  ⟨131,132,7,.progression 13,2050878979,14977778⟩,
  ⟨132,133,7,.progression 13,3962953939,28444263⟩,
  ⟨133,134,7,.progression 13,5680620823,39908637⟩,
  ⟨134,135,7,.progression 13,3659375598,25323398⟩,
  ⟨135,136,7,.progression 13,1762134024,12009133⟩,
  ⟨136,137,7,.progression 12,6631388748,43674925⟩,
  ⟨137,138,7,.progression 12,1564996734,9945650⟩,
  ⟨138,139,7,.progression 12,4518074008,28076176⟩,
  ⟨139,140,7,.progression 12,4330865222,26291738⟩,
  ⟨140,141,7,.progression 12,4123606468,24411445⟩,
  ⟨141,142,7,.progression 12,3948628758,22901208⟩,
  ⟨142,143,7,.progression 12,3759183120,21346974⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62148752500 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,7,.progression 12,4788835380,26722734⟩,
  ⟨144,145,7,.progression 12,5698743685,31280612⟩,
  ⟨145,146,7,.progression 12,3241330712,17526281⟩,
  ⟨146,147,7,.progression 12,3130618318,16792814⟩,
  ⟨147,148,7,.progression 12,2990838689,15907213⟩,
  ⟨148,149,6,.progression 12,2849109953,15066033⟩,
  ⟨149,150,6,.progression 12,4560549167,24053593⟩,
  ⟨150,151,6,.progression 11,5213593107,27100935⟩,
  ⟨151,152,6,.progression 11,4125978725,21061473⟩,
  ⟨152,153,6,.progression 11,3963013794,19983411⟩,
  ⟨153,154,6,.progression 11,3022372307,15055488⟩,
  ⟨154,155,6,.progression 11,4319555483,21308941⟩,
  ⟨155,156,6,.progression 11,2770087641,13584906⟩,
  ⟨156,157,6,.progression 11,4598419373,22436767⟩,
  ⟨157,158,6,.progression 11,3148066379,15334221⟩,
  ⟨158,159,6,.progression 11,3630134377,17688962⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62372151474 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 11,3460016276,16911712⟩,
  ⟨160,161,6,.progression 11,3854635677,18946094⟩,
  ⟨161,162,6,.progression 11,4730959548,23445306⟩,
  ⟨162,163,6,.progression 11,4011720837,20100743⟩,
  ⟨163,192,6,.progression 11,2885291167,14630883⟩,
  ⟨192,193,6,.progression 11,3672052937,18915137⟩,
  ⟨193,194,6,.progression 11,3517755671,18424560⟩,
  ⟨194,195,6,.progression 11,3816343820,20303354⟩,
  ⟨195,196,6,.progression 11,2417257939,13179347⟩,
  ⟨196,197,6,.progression 11,5381382376,30078714⟩,
  ⟨197,198,6,.progression 11,3308268444,18971606⟩,
  ⟨198,199,6,.progression 11,4581707029,26962870⟩,
  ⟨199,200,6,.progression 11,3361158493,20403913⟩,
  ⟨200,201,6,.progression 11,3230563572,20156369⟩,
  ⟨201,202,6,.progression 11,3400948996,21906392⟩,
  ⟨202,256,6,.progression 11,3263055962,21688192⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 59218143936 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 11,4259627663,29312834⟩,
  ⟨257,258,5,.progression 11,3000289121,21343733⟩,
  ⟨258,260,5,.progression 11,3901031567,28897420⟩,
  ⟨260,261,5,.progression 11,4231163114,32570651⟩,
  ⟨261,262,5,.progression 11,3100045222,24797221⟩,
  ⟨262,264,5,.progression 11,3193718527,26607157⟩,
  ⟨264,265,5,.progression 11,5035393893,43597414⟩,
  ⟨265,266,5,.progression 11,3140274439,28374544⟩,
  ⟨266,267,5,.progression 11,3612460165,34006958⟩,
  ⟨267,269,5,.progression 11,2883857065,28321376⟩,
  ⟨269,270,4,.progression 11,3879899603,39648066⟩,
  ⟨270,271,4,.progression 11,3879957918,41556587⟩,
  ⟨271,273,4,.progression 11,3724877720,41593067⟩,
  ⟨273,274,4,.progression 11,3882891926,45439116⟩,
  ⟨274,275,4,.progression 11,3563530304,43622790⟩,
  ⟨275,277,4,.progression 11,3567135124,45612304⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 59411454609 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3556991954,47594591⟩,
  ⟨278,279,4,.progression 10,3547448197,49492678⟩,
  ⟨279,281,4,.progression 10,3916762122,57131865⟩,
  ⟨281,282,2,.progression 10,3261350232,49556472⟩,
  ⟨282,283,3,.progression 10,3836296485,61074928⟩,
  ⟨283,284,3,.geometry,3560652588,57294628⟩,
  ⟨284,286,3,.geometry,3635554976,55589187⟩,
  ⟨286,287,3,.geometry,4000829801,57841458⟩,
  ⟨287,288,3,.geometry,3422947748,46795229⟩,
  ⟨288,290,3,.geometry,3861261037,50059456⟩,
  ⟨290,291,1,.geometry,3053012290,37549429⟩,
  ⟨291,320,1,.geometry,4075238571,47492994⟩,
  ⟨320,322,1,.geometry,3390079493,37368092⟩,
  ⟨322,323,1,.geometry,3415956856,35733581⟩,
  ⟨323,325,1,.geometry,4051916442,40115914⟩,
  ⟨325,326,1,.geometry,3948325011,36870232⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 59302184537 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3715597625,32841644⟩,
  ⟨327,328,1,.geometry,3497443085,29263640⟩,
  ⟨328,330,1,.geometry,3555693445,28159661⟩,
  ⟨330,331,1,.geometry,3599963130,26925399⟩,
  ⟨331,332,1,.geometry,3514590946,24814744⟩,
  ⟨332,334,0,.geometry,4013546323,26821325⟩,
  ⟨334,335,0,.geometry,3732415295,23639515⟩,
  ⟨335,336,0,.geometry,3627497001,21759075⟩,
  ⟨336,340,0,.geometry,3524196292,20004436⟩,
  ⟨340,341,0,.geometry,4016321613,21604239⟩,
  ⟨341,345,0,.geometry,3849590211,19597901⟩,
  ⟨345,349,0,.geometry,3463266751,16665259⟩,
  ⟨349,352,0,.geometry,3755996940,17113997⟩,
  ⟨352,384,0,.geometry,3813312381,16445401⟩,
  ⟨384,389,0,.geometry,3493707171,14203989⟩,
  ⟨389,394,0,.geometry,3856175307,14849213⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 59384022954 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3918059255,14223977⟩,
  ⟨398,402,0,.geometry,3940378827,13508202⟩,
  ⟨402,407,0,.geometry,3886189877,12563078⟩,
  ⟨407,411,0,.geometry,3611112703,11034532⟩,
  ⟨411,418,13,.geometry,3864540091,11164447⟩,
  ⟨418,452,13,.geometry,3676072459,10071368⟩,
  ⟨452,458,13,.geometry,4063862016,10532742⟩,
  ⟨458,463,13,.geometry,3674466373,9010542⟩,
  ⟨463,470,13,.geometry,3760542146,8729077⟩,
  ⟨470,475,13,.geometry,4233992235,9288047⟩,
  ⟨475,482,13,.geometry,3819667499,7922509⟩,
  ⟨482,516,13,.geometry,3895443105,7632153⟩,
  ⟨516,522,13,.geometry,3808422060,7056505⟩,
  ⟨522,528,13,.geometry,3850957736,6743246⟩,
  ⟨528,533,13,.geometry,4251400597,7022593⟩,
  ⟨533,540,13,.geometry,3749914423,5846197⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 62157370617 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,13,.geometry,3853271249,5671189⟩,
  ⟨546,581,13,.geometry,4052581337,5624698⟩,
  ⟨581,589,13,.geometry,4075011009,5331934⟩,
  ⟨589,596,13,.geometry,4006524202,4938648⟩,
  ⟨596,604,13,.geometry,4183700796,4856685⟩,
  ⟨604,611,13,.geometry,4143334452,4532839⟩,
  ⟨611,647,13,.geometry,4006897929,4121255⟩,
  ⟨647,654,13,.geometry,4113408737,3981167⟩,
  ⟨654,662,13,.geometry,4083503725,3718318⟩,
  ⟨662,674,13,.geometry,4376416148,3743089⟩,
  ⟨674,716,13,.geometry,4252650500,3414455⟩,
  ⟨716,728,13,.geometry,4400741050,3314993⟩,
  ⟨728,769,13,.geometry,4366836330,3087094⟩,
  ⟨769,782,13,.geometry,4354271180,2884196⟩,
  ⟨782,795,12,.geometry,4575224792,2851711⟩,
  ⟨795,837,12,.geometry,4455537223,2620918⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 67364603848 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,851,12,.geometry,4476675317,2483330⟩,
  ⟨851,852,12,.off,20751945,0⟩,
  ⟨852,866,12,.off,4530600124,0⟩,
  ⟨866,910,12,.off,4538187070,0⟩,
  ⟨910,924,12,.off,4550631680,0⟩,
  ⟨924,968,12,.off,4731767346,0⟩,
  ⟨968,981,12,.off,4675132099,0⟩,
  ⟨981,1024,12,.off,4779652693,0⟩,
  ⟨1024,1037,12,.off,4663498255,0⟩,
  ⟨1037,1051,12,.off,4943235132,0⟩,
  ⟨1051,1097,12,.off,4783890154,0⟩,
  ⟨1097,1155,12,.off,4801809945,0⟩,
  ⟨1155,1182,12,.off,5020103026,0⟩,
  ⟨1182,1229,12,.off,3551706360,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 183021 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 183021 60070124476 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149202254447 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68227118741) (y := 80975135706) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235862441957 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86660187510) (y := 149202254447) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 121590295410 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62372151474) (y := 59218143936) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 183739047910 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62148752500) (y := 121590295410) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 419601489867 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235862441957) (y := 183739047910) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 118686207491 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 59302184537) (y := 59384022954) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 178097662100 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 59411454609) (y := 118686207491) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_183021 (atoms : Atoms) : Ideal.Paid params 45110 183021 127434728324 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 98458) (c := 183021)
    (x := 67364603848) (y := 60070124476) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_183021 (atoms : Atoms) : Ideal.Paid params 20670 183021 189592098941 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 183021)
    (x := 62157370617) (y := 127434728324) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_183021 atoms)

private theorem M1996_183021 (atoms : Atoms) : Ideal.Paid params 1996 183021 367689761041 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 183021)
    (x := 178097662100) (y := 189592098941) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_183021 atoms)

private theorem M29_183021 (atoms : Atoms) : Ideal.Paid params 29 183021 787291250908 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 183021)
    (x := 419601489867) (y := 367689761041) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_183021 atoms)

private theorem budget : ticks 212592736864 ≤ params.sharpMainLo - ticks 787291250908 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 212592736864 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 787291250908) (amount := 212592736864)
    valid logRange (M29_183021 atoms) budget

end Ideal.G242
