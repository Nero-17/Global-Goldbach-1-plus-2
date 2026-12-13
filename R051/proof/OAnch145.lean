import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G145 and Blocks.VerifiedGroups.V145. -/
namespace Ideal.G145

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨312900721000000,320723239025000,23,120861⟩
def heads : Array DesignQuote := #[
  ⟨1,4,24419889877370037404,8148196080610732635,6206061373506733986159499⟩,
  ⟨1,5,47310238652247281642,12906657046321724790,5764944266076108286162868⟩,
  ⟨1,6,81067642189424923872,19306519715935272666,5491147440774340610302890⟩,
  ⟨2,5,60892584651865433208,14596178018416863577,5658467722903198634439543⟩,
  ⟨2,6,110964480769281679958,22932841232781879889,5324777842066669279485195⟩,
  ⟨2,7,178958436659313918462,33647398283663709416,5056685117292021763538967⟩,
  ⟨3,7,257186002486794698142,41972922778539701870,5010893865838196035342477⟩,
  ⟨4,7,350436851704348362933,50625480077613434796,5001783149718490224369127⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22785573702,1037861423⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17914993207,662895820⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16724459419,584349225⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13946658423,421488963⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74078280182 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,7,.progression 5,12557833211,350910373⟩,
  ⟨22,24,7,.progression 5,11962640457,322900938⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,7,.progression 4,10927554297,274853972⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9673571601,222338940⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,7,.progression 3,8679095288,183245936⟩,
  ⟨35,66,7,.progression 3,8394135543,172721239⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,7,.progression 1,7636211928,145961830⟩,
  ⟨70,72,7,.progression 1,7201720425,131650932⟩,
  ⟨72,75,6,.progression 1,7004397807,125476004⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 85967220721 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 1,6469105300,109540577⟩,
  ⟨79,80,6,.progression 1,6156729407,100848785⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 0,5738549518,88956560⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 0,5264407374,76505399⟩,
  ⟨84,85,6,.progression 0,10015313394,140470995⟩,
  ⟨85,86,6,.progression 0,9459811363,127594419⟩,
  ⟨86,87,6,.progression 0,4520826272,59195173⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,7924289616,94323552⟩,
  ⟨90,91,6,.progression 11,3731514671,42483212⟩,
  ⟨91,92,6,.progression 11,3677368130,41420084⟩,
  ⟨92,93,6,.progression 11,6820808729,72914365⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 70732976895 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 11,3259595224,33819585⟩,
  ⟨94,95,6,.progression 11,3141067603,31836670⟩,
  ⟨95,96,6,.progression 11,6026858918,59574028⟩,
  ⟨96,97,6,.progression 11,5694631776,54488348⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,6,.progression 11,10527090643,96729422⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,6,.progression 11,2434638192,21598289⟩,
  ⟨129,130,6,.progression 10,6819528676,58719641⟩,
  ⟨130,131,6,.progression 10,6500151982,54283457⟩,
  ⟨131,132,6,.progression 10,2053770659,16607185⟩,
  ⟨132,133,6,.progression 10,3969094141,31480343⟩,
  ⟨133,134,6,.progression 10,5690513002,44055891⟩,
  ⟨134,135,6,.progression 10,3666302748,27898819⟩,
  ⟨135,136,6,.progression 10,1765774439,13200340⟩,
  ⟨136,137,6,.progression 10,6647051600,48439556⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 68788801177 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,6,.progression 10,1569160185,11196998⟩,
  ⟨138,139,6,.progression 10,4531041317,31942278⟩,
  ⟨139,140,6,.progression 10,4344341312,30274280⟩,
  ⟨140,141,5,.progression 10,4135820562,28520417⟩,
  ⟨141,142,5,.progression 10,3959614604,27115129⟩,
  ⟨142,143,5,.progression 10,3768838519,25672743⟩,
  ⟨143,144,5,.progression 10,4800139421,32620571⟩,
  ⟨144,145,5,.progression 9,5710853841,38126321⟩,
  ⟨145,146,5,.progression 9,3247345173,21290381⟩,
  ⟨146,147,5,.progression 9,3135853384,20353883⟩,
  ⟨147,148,5,.progression 9,2995089250,19222824⟩,
  ⟨148,149,5,.progression 9,2853860989,18148085⟩,
  ⟨149,150,5,.progression 9,4569834717,28896484⟩,
  ⟨150,151,5,.progression 9,5226629989,32909576⟩,
  ⟨151,152,5,.progression 9,4138452017,26019489⟩,
  ⟨152,153,5,.progression 9,3976693958,25028187⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 63380906884 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3034419442,19169557⟩,
  ⟨154,155,5,.progression 9,4339231898,27592572⟩,
  ⟨155,156,5,.progression 9,2784033306,17831498⟩,
  ⟨156,157,5,.progression 9,4624720486,29998930⟩,
  ⟨157,158,5,.progression 9,3167900079,20807494⟩,
  ⟨158,159,5,.progression 9,3655074709,24334712⟩,
  ⟨159,160,5,.progression 9,3486281250,23647710⟩,
  ⟨160,161,5,.progression 9,3886708547,26902232⟩,
  ⟨161,162,5,.progression 9,4773980065,33796432⟩,
  ⟨162,163,5,.progression 9,4051511169,29408006⟩,
  ⟨163,192,5,.progression 9,2916132313,21680167⟩,
  ⟨192,193,5,.progression 9,3714603384,28413430⟩,
  ⟨193,194,5,.progression 9,3561579429,28012099⟩,
  ⟨194,195,5,.progression 9,3866821439,31172504⟩,
  ⟨195,196,5,.progression 9,2451979622,20502042⟩,
  ⟨196,197,5,.progression 9,5464609848,47325575⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 60210181946 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,5,.progression 9,3363079148,30155303⟩,
  ⟨198,199,5,.progression 9,4662602560,43246338⟩,
  ⟨199,200,5,.progression 9,3424834746,33040139⟩,
  ⟨200,201,5,.progression 9,3295415486,32883886⟩,
  ⟨201,202,4,.progression 9,3469188552,36016826⟩,
  ⟨202,256,4,.progression 9,3324678070,35901617⟩,
  ⟨256,257,4,.progression 9,4341954313,48836184⟩,
  ⟨257,258,4,.progression 9,3060220527,35755480⟩,
  ⟨258,260,4,.progression 9,3982090715,48701234⟩,
  ⟨260,261,4,.progression 9,4322382195,55172417⟩,
  ⟨261,262,4,.progression 9,3169350572,42197740⟩,
  ⟨262,264,4,.progression 9,3267887298,45476103⟩,
  ⟨264,265,4,.progression 9,5156579934,74794021⟩,
  ⟨265,266,2,.progression 9,3217533295,48860203⟩,
  ⟨266,267,3,.progression 9,3695012305,58748429⟩,
  ⟨267,269,3,.progression 9,2943612161,49073789⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 59415281586 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,3,.progression 8,3957268075,68739966⟩,
  ⟨270,271,3,.progression 8,3958533682,72021456⟩,
  ⟨271,273,3,.progression 8,3801381221,72063752⟩,
  ⟨273,274,3,.progression 8,3963945857,78705391⟩,
  ⟨274,275,1,.progression 8,3636210540,75542261⟩,
  ⟨275,277,1,.geometry,3637869113,73372941⟩,
  ⟨277,278,1,.geometry,3625313491,69165483⟩,
  ⟨278,279,1,.geometry,3613375162,65314635⟩,
  ⟨279,281,1,.geometry,3986869761,68040119⟩,
  ⟨281,282,1,.geometry,3318499028,53736130⟩,
  ⟨282,283,1,.geometry,3911941500,59850003⟩,
  ⟨283,284,1,.geometry,3638942969,52739332⟩,
  ⟨284,286,1,.geometry,3723910233,51169485⟩,
  ⟨286,287,1,.geometry,4108627335,53242687⟩,
  ⟨287,288,1,.geometry,3524554775,43074705⟩,
  ⟨288,290,0,.geometry,3982114878,46079406⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 61392215372 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3148614061,34564008⟩,
  ⟨291,320,0,.geometry,4203681961,43716996⟩,
  ⟨320,322,0,.geometry,3497674143,34397090⟩,
  ⟨322,323,0,.geometry,3525108704,32892535⟩,
  ⟨323,325,0,.geometry,4182344906,36926445⟩,
  ⟨325,326,0,.geometry,4076449191,33938817⟩,
  ⟨326,327,0,.geometry,3837117933,30230528⟩,
  ⟨327,328,0,.geometry,3612753345,26936998⟩,
  ⟨328,330,0,.geometry,3673901585,25920794⟩,
  ⟨330,331,0,.geometry,3720710456,24784665⟩,
  ⟨331,332,0,.geometry,3633563221,22841821⟩,
  ⟨332,334,0,.geometry,4155550567,24688868⟩,
  ⟨334,335,0,.geometry,3879023353,21760033⟩,
  ⟨335,336,0,.geometry,3784852719,20029100⟩,
  ⟨336,340,11,.geometry,3680051951,18413967⟩,
  ⟨340,341,11,.geometry,4192466238,19886579⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 61255793578 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4016930188,18039758⟩,
  ⟨345,349,11,.geometry,3612397878,15340279⟩,
  ⟨349,352,11,.geometry,3916202630,15753342⟩,
  ⟨352,384,11,.geometry,3974352877,15137906⟩,
  ⟨384,389,11,.geometry,3639623662,13074700⟩,
  ⟨389,394,11,.geometry,4015533919,13668627⟩,
  ⟨394,398,11,.geometry,4078055556,13093103⟩,
  ⟨398,402,11,.geometry,4099361903,12434238⟩,
  ⟨402,407,11,.geometry,4040996264,11564258⟩,
  ⟨407,411,11,.geometry,3753146500,10157241⟩,
  ⟨411,418,11,.geometry,4028221836,10276830⟩,
  ⟨418,452,11,.geometry,3846889920,9270658⟩,
  ⟨452,458,11,.geometry,4270819927,9695355⟩,
  ⟨458,463,11,.geometry,3878527582,8294177⟩,
  ⟨463,470,11,.geometry,3987160961,8035093⟩,
  ⟨470,475,11,.geometry,4510453360,8549628⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 63861060156 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,11,.geometry,4088774971,7292656⟩,
  ⟨482,516,11,.geometry,4190981041,7025388⟩,
  ⟨516,522,11,.geometry,4118192489,6495509⟩,
  ⟨522,528,11,.geometry,4186155545,6207158⟩,
  ⟨528,533,11,.geometry,4647227741,6464302⟩,
  ⟨533,540,11,.geometry,4122232675,5381433⟩,
  ⟨540,546,11,.geometry,4260220036,5220343⟩,
  ⟨546,581,11,.geometry,4507377514,5177553⟩,
  ⟨581,589,10,.geometry,4541233697,4908068⟩,
  ⟨589,596,10,.geometry,4459821274,4546052⟩,
  ⟨596,604,10,.geometry,4651586261,4470610⟩,
  ⟨604,611,10,.geometry,4601258494,4172514⟩,
  ⟨611,647,10,.geometry,4444160084,3793654⟩,
  ⟨647,654,10,.geometry,4556546470,3664708⟩,
  ⟨654,659,10,.geometry,2559142324,1963294⟩,
  ⟨659,662,10,.off,1957431743,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 69975 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 69975 65969125601 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨662,674,10,.off,4835158650,0⟩,
  ⟨674,716,10,.off,4691961114,0⟩,
  ⟨716,728,10,.off,4848518715,0⟩,
  ⟨728,769,10,.off,4804341384,0⟩,
  ⟨769,782,10,.off,4783471290,0⟩,
  ⟨782,795,10,.off,5039896222,0⟩,
  ⟨795,837,10,.off,4936686923,0⟩,
  ⟨837,852,10,.off,5013251441,0⟩,
  ⟨852,866,10,.off,5081706346,0⟩,
  ⟨866,910,10,.off,5122603236,0⟩,
  ⟨910,924,10,.off,5170083449,0⟩,
  ⟨924,928,10,.off,1105531469,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 120861 69975 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 69975 120861 55433210239 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M39_152 (atoms : Atoms) : Ideal.Paid params 39 152 156700197616 [] :=
  Ideal.Paid.append (o := params) (a := 39) (b := 75) (c := 152)
    (x := 85967220721) (y := 70732976895) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M23_152 (atoms : Atoms) : Ideal.Paid params 23 152 230778477798 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 152)
    (x := 74078280182) (y := 156700197616) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M39_152 atoms)

private theorem M321_1491 (atoms : Atoms) : Ideal.Paid params 321 1491 123591088830 [] :=
  Ideal.Paid.append (o := params) (a := 321) (b := 689) (c := 1491)
    (x := 63380906884) (y := 60210181946) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M152_1491 (atoms : Atoms) : Ideal.Paid params 152 1491 192379890007 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 1491)
    (x := 68788801177) (y := 123591088830) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M321_1491 atoms)

private theorem M23_1491 (atoms : Atoms) : Ideal.Paid params 23 1491 423158367805 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 152) (c := 1491)
    (x := 230778477798) (y := 192379890007) (xs := []) (ys := [])
    (by decide) (by decide) (M23_152 atoms) (M152_1491 atoms)

private theorem M3245_15427 (atoms : Atoms) : Ideal.Paid params 3245 15427 122648008950 [] :=
  Ideal.Paid.append (o := params) (a := 3245) (b := 7073) (c := 15427)
    (x := 61392215372) (y := 61255793578) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1491_15427 (atoms : Atoms) : Ideal.Paid params 1491 15427 182063290536 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 15427)
    (x := 59415281586) (y := 122648008950) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M3245_15427 atoms)

private theorem M33664_120861 (atoms : Atoms) : Ideal.Paid params 33664 120861 121402335840 [] :=
  Ideal.Paid.append (o := params) (a := 33664) (b := 69975) (c := 120861)
    (x := 65969125601) (y := 55433210239) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M15427_120861 (atoms : Atoms) : Ideal.Paid params 15427 120861 185263395996 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 120861)
    (x := 63861060156) (y := 121402335840) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M33664_120861 atoms)

private theorem M1491_120861 (atoms : Atoms) : Ideal.Paid params 1491 120861 367326686532 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 15427) (c := 120861)
    (x := 182063290536) (y := 185263395996) (xs := []) (ys := [])
    (by decide) (by decide) (M1491_15427 atoms) (M15427_120861 atoms)

private theorem M23_120861 (atoms : Atoms) : Ideal.Paid params 23 120861 790485054337 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 1491) (c := 120861)
    (x := 423158367805) (y := 367326686532) (xs := []) (ys := [])
    (by decide) (by decide) (M23_1491 atoms) (M1491_120861 atoms)

private theorem budget : ticks 209418395679 ≤ params.sharpMainLo - ticks 790485054337 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 209418395679 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 790485054337) (amount := 209418395679)
    valid logRange (M23_120861 atoms) budget

end Ideal.G145
