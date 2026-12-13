import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G568 and Blocks.VerifiedGroups.V568. -/
namespace Ideal.G568

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨100000000000000000,104800000000000000,47,1587383⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1659058391416556716,553580696675911291,7537584605703932880978793⟩,
  ⟨1,5,3214202098838815283,876866011663812242,7001824915592623926203339⟩,
  ⟨2,5,4136972395259239485,991650460580864714,6872503611082997626774782⟩,
  ⟨2,6,7538799958625131853,1558035435181858598,6467219879985865206244212⟩,
  ⟨2,7,12158230805950240553,2285972256795064784,6141607309702698988040165⟩,
  ⟨2,8,18198700264376265459,3188958665206111923,5900389486843022660047612⟩,
  ⟨2,9,25865663865798059780,4276876491927781360,5727056351543072475087652⟩,
  ⟨2,10,35025594675992702759,5540370606241373163,5577155204928969003426284⟩,
  ⟨2,11,45949824154739049820,6991809474383420401,5461474818786951322239089⟩,
  ⟨2,12,58596579527331807900,8627776931829002892,5364290398286436818068572⟩,
  ⟨2,13,72905143568100802259,10445314185509183057,5277672030499824212199663⟩,
  ⟨3,13,121979109769048458627,15226126801934632440,5101274609713705393867168⟩,
  ⟨4,13,213217916889527389278,23068940297692642431,5045704636157670087776825⟩,
  ⟨5,13,366269183651875276193,34757700734747516866,5020090162121720292070284⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨26,27,13,.progression 10,10962957712,259356929⟩,
  ⟨27,28,14,.geometry,0,0⟩,
  ⟨28,29,14,.geometry,0,0⟩,
  ⟨29,31,13,.progression 10,9704181524,207002864⟩,
  ⟨31,32,14,.geometry,0,0⟩,
  ⟨32,33,14,.geometry,0,0⟩,
  ⟨33,35,13,.progression 9,8705883514,169594196⟩,
  ⟨35,66,13,.progression 9,8419822833,159580568⟩,
  ⟨66,67,14,.geometry,0,0⟩,
  ⟨67,70,13,.progression 8,7658967095,134021508⟩,
  ⟨70,72,13,.progression 8,7222789076,120402145⟩,
  ⟨72,75,13,.progression 7,7025027968,114394992⟩,
  ⟨75,76,14,.geometry,0,0⟩,
  ⟨76,79,13,.progression 7,6488692933,98866515⟩,
  ⟨79,80,13,.progression 7,6175706167,90387698⟩,
  ⟨80,81,14,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 89 47 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 47 89 73717636237 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨81,82,13,.progression 6,5756705067,79528797⟩,
  ⟨82,83,14,.geometry,0,0⟩,
  ⟨83,84,13,.progression 6,5281627716,67981837⟩,
  ⟨84,85,13,.progression 5,10048735836,124156959⟩,
  ⟨85,86,13,.progression 5,9492128809,111809097⟩,
  ⟨86,87,13,.progression 5,4536567193,51487247⟩,
  ⟨87,88,14,.geometry,0,0⟩,
  ⟨88,89,14,.geometry,0,0⟩,
  ⟨89,90,12,.progression 4,7951673896,81328378⟩,
  ⟨90,91,12,.progression 4,3743486640,36441614⟩,
  ⟨91,92,12,.progression 4,3688933437,35481550⟩,
  ⟨92,93,12,.progression 4,6839933557,61994842⟩,
  ⟨93,94,12,.progression 4,3268020126,28612064⟩,
  ⟨94,95,12,.progression 4,3148595021,26817447⟩,
  ⟨95,96,12,.progression 3,6039974316,49776744⟩,
  ⟨96,97,12,.progression 3,5705215397,44902614⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 182 89 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 89 182 76301916201 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨97,98,14,.geometry,0,0⟩,
  ⟨98,99,12,.progression 3,10541637817,78040085⟩,
  ⟨99,128,14,.geometry,0,0⟩,
  ⟨128,129,12,.progression 2,2436749930,16990814⟩,
  ⟨129,130,12,.progression 2,6822090320,44942389⟩,
  ⟨130,131,12,.progression 2,6500208422,41188543⟩,
  ⟨131,132,12,.progression 1,2052898184,12456802⟩,
  ⟨132,133,12,.progression 1,3966249303,23412937⟩,
  ⟨133,134,12,.progression 1,5684146212,32377330⟩,
  ⟨134,135,12,.progression 1,3661036220,20307906⟩,
  ⟨135,136,12,.progression 1,1762598010,9503145⟩,
  ⟨136,137,12,.progression 1,6630968991,34214535⟩,
  ⟨137,138,12,.progression 0,1564381364,7717673⟩,
  ⟨138,139,12,.progression 0,4515248042,21590021⟩,
  ⟨139,140,12,.progression 0,4326996356,20004159⟩,
  ⟨140,141,12,.progression 0,4118575309,18330701⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 388 182 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 182 388 64964861520 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨141,142,12,.progression 0,3942608856,16984399⟩,
  ⟨142,143,11,.progression 0,3750715194,15596397⟩,
  ⟨143,144,11,.progression 0,4773632770,19238206⟩,
  ⟨144,145,11,.progression 17,5674685756,22112453⟩,
  ⟨145,146,11,.progression 17,3223749171,12025959⟩,
  ⟨146,147,11,.progression 17,3111067261,11290159⟩,
  ⟨147,148,11,.progression 17,2968790744,10398880⟩,
  ⟨148,149,11,.progression 17,2826031291,9548568⟩,
  ⟨149,150,11,.progression 17,4521410685,14841551⟩,
  ⟨150,151,11,.progression 17,5165683104,16400313⟩,
  ⟨151,152,11,.progression 17,4085241699,12539054⟩,
  ⟨152,153,11,.progression 17,3921660222,11738672⟩,
  ⟨153,154,11,.progression 17,2988719429,8697877⟩,
  ⟨154,155,11,.progression 17,4268235416,12095668⟩,
  ⟨155,156,11,.progression 17,2735435295,7598859⟩,
  ⟨156,157,11,.progression 17,4536759635,12293779⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 835 388 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 388 835 62707827322 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨157,158,11,.progression 17,3103453289,8259315⟩,
  ⟨158,159,11,.progression 16,3575970067,9288558⟩,
  ⟨159,160,11,.progression 16,3405111753,8567123⟩,
  ⟨160,161,11,.progression 16,3789769110,9261730⟩,
  ⟨161,162,11,.progression 16,4646532978,11046589⟩,
  ⟨162,163,11,.progression 16,3935769242,9115831⟩,
  ⟨163,192,11,.progression 16,2827735302,6409844⟩,
  ⟨192,193,11,.progression 16,3594451545,7971047⟩,
  ⟨193,194,11,.progression 16,3439375766,7488888⟩,
  ⟨194,195,11,.progression 16,3727437599,8003032⟩,
  ⟨195,196,11,.progression 16,2357313493,4975453⟩,
  ⟨196,197,11,.progression 16,5240095748,10916186⟩,
  ⟨197,198,11,.progression 16,3216589552,6634115⟩,
  ⟨198,199,11,.progression 16,4448139972,9108839⟩,
  ⟨199,200,11,.progression 16,3257439110,6634948⟩,
  ⟨200,201,11,.progression 15,3126039228,6265274⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1811 835 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 835 1811 57821170526 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨201,202,11,.progression 15,3285003095,6460901⟩,
  ⟨202,256,11,.progression 15,3146206728,6091262⟩,
  ⟨256,257,11,.progression 15,4106141517,7840217⟩,
  ⟨257,258,10,.progression 15,2888808298,5462940⟩,
  ⟨258,260,10,.progression 15,3749059228,7030706⟩,
  ⟨260,261,10,.progression 15,4058939652,7572612⟩,
  ⟨261,262,10,.progression 15,2968328426,5523407⟩,
  ⟨262,264,10,.progression 15,3051823846,5677890⟩,
  ⟨264,265,10,.progression 15,4802171296,8954185⟩,
  ⟨265,266,10,.progression 15,2988067188,5599585⟩,
  ⟨266,267,9,.progression 15,3429360853,6473746⟩,
  ⟨267,269,9,.progression 15,2728893887,5206590⟩,
  ⟨269,270,9,.progression 15,3664683323,7074575⟩,
  ⟨270,271,9,.progression 15,3661154483,7180350⟩,
  ⟨271,273,9,.progression 15,3511649293,6997858⟩,
  ⟨273,274,8,.progression 15,3654594042,7434384⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3942 1811 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1811 3942 55801466363 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨274,275,8,.progression 15,3347415138,6961654⟩,
  ⟨275,277,8,.progression 15,3344158150,7117798⟩,
  ⟨277,278,8,.progression 15,3327349888,7270888⟩,
  ⟨278,279,8,.progression 15,3311097069,7434093⟩,
  ⟨279,281,8,.progression 15,3646885697,8440349⟩,
  ⟨281,282,7,.progression 15,3028124346,7219720⟩,
  ⟨282,283,7,.progression 15,3559060358,8775191⟩,
  ⟨283,284,7,.progression 15,3300978626,8412328⟩,
  ⟨284,286,7,.progression 15,3367957275,8874534⟩,
  ⟨286,287,7,.progression 15,3703250260,10131841⟩,
  ⟨287,288,7,.progression 15,3165596416,8999475⟩,
  ⟨288,290,7,.progression 15,3567889857,10525931⟩,
  ⟨290,291,7,.progression 15,2820444027,8641303⟩,
  ⟨291,320,6,.progression 15,3761275040,11995746⟩,
  ⟨320,322,6,.progression 15,3124495294,10395701⟩,
  ⟨322,323,6,.progression 15,3144014148,10888694⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 8595 3942 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3942 8595 53662076835 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨323,325,6,.progression 15,3723740759,13455759⟩,
  ⟨325,326,6,.progression 15,3622517592,13696577⟩,
  ⟨326,327,6,.progression 15,3403471450,13429522⟩,
  ⟨327,328,5,.progression 15,3194676812,13169514⟩,
  ⟨328,330,5,.progression 15,3237510101,13948681⟩,
  ⟨330,331,5,.progression 15,3266536959,14734885⟩,
  ⟨331,332,5,.progression 15,3177619408,15010874⟩,
  ⟨332,334,5,.progression 15,3619857600,17884083⟩,
  ⟨334,335,5,.progression 15,3365065108,17396939⟩,
  ⟨335,336,5,.progression 14,3269198223,17690781⟩,
  ⟨336,340,5,.progression 14,3174786778,17947402⟩,
  ⟨340,341,5,.progression 14,3616596160,21334606⟩,
  ⟨341,345,5,.progression 14,3464898908,21349602⟩,
  ⟨345,349,4,.progression 14,3113499060,20070133⟩,
  ⟨349,352,4,.geometry,3368655482,22449426⟩,
  ⟨352,384,4,.geometry,3411593366,21572389⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 18749 8595 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 8595 18749 54305364939 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨384,389,4,.geometry,3117057492,18632197⟩,
  ⟨389,394,4,.geometry,3431433193,19478573⟩,
  ⟨394,398,4,.geometry,3476247031,18658414⟩,
  ⟨398,402,4,.geometry,3485715155,17719489⟩,
  ⟨402,407,4,.geometry,3427035459,16479713⟩,
  ⟨407,411,4,.geometry,3174611215,14474630⟩,
  ⟨411,418,4,.geometry,3397582667,14645046⟩,
  ⟨418,452,4,.geometry,3235443935,13211189⟩,
  ⟨452,458,3,.geometry,3572475447,13816398⟩,
  ⟨458,463,3,.geometry,3225931303,11819639⟩,
  ⟨463,470,3,.geometry,3297045838,11450425⟩,
  ⟨470,475,3,.geometry,3706789782,12183655⟩,
  ⟨475,482,3,.geometry,3339095991,10392399⟩,
  ⟨482,516,3,.geometry,3400015500,10011521⟩,
  ⟨516,522,3,.geometry,3318792074,9256410⟩,
  ⟨522,528,3,.geometry,3350289820,8845487⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 40917 18749 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 18749 40917 54176637087 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨528,533,3,.geometry,3692120924,9211920⟩,
  ⟨533,540,2,.geometry,3245896181,7668774⟩,
  ⟨540,546,2,.geometry,3319578616,7439204⟩,
  ⟨546,581,2,.geometry,3473919925,7378217⟩,
  ⟨581,589,2,.geometry,3475141279,6994179⟩,
  ⟨589,596,2,.geometry,3398378230,6478282⟩,
  ⟨596,604,2,.geometry,3528926252,6370763⟩,
  ⟨604,611,2,.geometry,3475127291,5945954⟩,
  ⟨611,647,1,.geometry,3337717953,5406055⟩,
  ⟨647,654,1,.geometry,3402449220,5222291⟩,
  ⟨654,662,1,.geometry,3353375580,4877496⟩,
  ⟨662,674,1,.geometry,3566663216,4909985⟩,
  ⟨674,716,1,.geometry,3438631604,4478895⟩,
  ⟨716,728,1,.geometry,3529567375,4348423⟩,
  ⟨728,769,1,.geometry,3473525790,4049472⟩,
  ⟨769,782,1,.geometry,3433659013,3783318⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 89305 40917 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 40917 89305 55239241677 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨782,795,1,.geometry,3591255127,3740701⟩,
  ⟨795,837,1,.geometry,3491357847,3437955⟩,
  ⟨837,852,1,.geometry,3517937635,3272208⟩,
  ⟨852,866,0,.geometry,3526784374,3105669⟩,
  ⟨866,910,0,.geometry,3513603991,2930630⟩,
  ⟨910,924,0,.geometry,3503527728,2767332⟩,
  ⟨924,968,0,.geometry,3621961652,2709142⟩,
  ⟨968,981,0,.geometry,3557019516,2517374⟩,
  ⟨981,1024,0,.geometry,3613869338,2419385⟩,
  ⟨1024,1037,0,.geometry,3503654871,2219957⟩,
  ⟨1037,1051,0,.geometry,3689007666,2209195⟩,
  ⟨1051,1097,0,.geometry,3545764640,2007596⟩,
  ⟨1097,1155,0,.geometry,3534084358,1891361⟩,
  ⟨1155,1182,0,.geometry,3667661411,1853114⟩,
  ⟨1182,1238,0,.geometry,3648049523,1740699⟩,
  ⟨1238,1291,0,.geometry,3689073018,1662415⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 194929 89305 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 89305 194929 57255097428 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1291,1345,0,.geometry,3642800594,1548754⟩,
  ⟨1345,1372,17,.geometry,3769237181,1513233⟩,
  ⟨1372,1377,17,.geometry,3689130920,1401810⟩,
  ⟨1377,1410,17,.geometry,3670808410,1321645⟩,
  ⟨1410,1415,17,.geometry,3765408880,1282338⟩,
  ⟨1415,1420,17,.geometry,3678001267,1185773⟩,
  ⟨1420,1425,17,.geometry,3784449209,1154020⟩,
  ⟨1425,1429,17,.geometry,3706162195,1068974⟩,
  ⟨1429,1433,17,.geometry,3707447570,1010808⟩,
  ⟨1433,1439,17,.geometry,3840057148,989377⟩,
  ⟨1439,1443,17,.geometry,3863555671,940489⟩,
  ⟨1443,1476,17,.geometry,3826584236,879315⟩,
  ⟨1476,1480,17,.geometry,3828356127,830519⟩,
  ⟨1480,1485,17,.geometry,3800435102,777775⟩,
  ⟨1485,1490,17,.geometry,3845529845,742885⟩,
  ⟨1490,1495,17,.geometry,3937581910,716870⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 425493 194929 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 194929 425493 60372910850 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1495,1499,17,.geometry,3957720302,679136⟩,
  ⟨1499,1539,17,.geometry,3902537203,630741⟩,
  ⟨1539,1541,17,.geometry,423166548,66115⟩,
  ⟨1541,1544,17,.off,3583860670,0⟩,
  ⟨1544,1549,17,.off,4037539779,0⟩,
  ⟨1549,1554,17,.off,4064829002,0⟩,
  ⟨1554,1600,17,.off,4063917456,0⟩,
  ⟨1600,1605,17,.off,4161469421,0⟩,
  ⟨1605,1610,17,.off,4158404994,0⟩,
  ⟨1610,1615,17,.off,4196370542,0⟩,
  ⟨1615,1666,17,.off,4275451279,0⟩,
  ⟨1666,1671,17,.off,4338454480,0⟩,
  ⟨1671,1676,16,.off,4347303765,0⟩,
  ⟨1676,1729,16,.off,4426658011,0⟩,
  ⟨1729,1734,16,.off,4424240911,0⟩,
  ⟨1734,1739,16,.off,4466257581,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 884559 425493 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 425493 884559 62829557936 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1739,1795,16,.off,4481708410,0⟩,
  ⟨1795,1800,16,.off,4506143896,0⟩,
  ⟨1800,1856,16,.off,4548839646,0⟩,
  ⟨1856,1861,16,.off,4554790570,0⟩,
  ⟨1861,1920,16,.off,4665253129,0⟩,
  ⟨1920,1925,16,.off,4726569239,0⟩,
  ⟨1925,1985,16,.off,4682071624,0⟩,
  ⟨1985,1991,16,.off,4792453254,0⟩,
  ⟨1991,2051,16,.off,4810610378,0⟩,
  ⟨2051,2058,16,.off,4906817094,0⟩,
  ⟨2058,2122,16,.off,4987053823,0⟩,
  ⟨2122,3524,16,.off,4879113556,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1587383 884559 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 884559 1587383 56541424619 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M89_388 (atoms : Atoms) : Ideal.Paid params 89 388 141266777721 [] :=
  Ideal.Paid.append (o := params) (a := 89) (b := 182) (c := 388)
    (x := 76301916201) (y := 64964861520) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M47_388 (atoms : Atoms) : Ideal.Paid params 47 388 214984413958 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 89) (c := 388)
    (x := 73717636237) (y := 141266777721) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M89_388 atoms)

private theorem M388_1811 (atoms : Atoms) : Ideal.Paid params 388 1811 120528997848 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 835) (c := 1811)
    (x := 62707827322) (y := 57821170526) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1811_8595 (atoms : Atoms) : Ideal.Paid params 1811 8595 109463543198 [] :=
  Ideal.Paid.append (o := params) (a := 1811) (b := 3942) (c := 8595)
    (x := 55801466363) (y := 53662076835) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M388_8595 (atoms : Atoms) : Ideal.Paid params 388 8595 229992541046 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 1811) (c := 8595)
    (x := 120528997848) (y := 109463543198) (xs := []) (ys := [])
    (by decide) (by decide) (M388_1811 atoms) (M1811_8595 atoms)

private theorem M47_8595 (atoms : Atoms) : Ideal.Paid params 47 8595 444976955004 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 388) (c := 8595)
    (x := 214984413958) (y := 229992541046) (xs := []) (ys := [])
    (by decide) (by decide) (M47_388 atoms) (M388_8595 atoms)

private theorem M18749_89305 (atoms : Atoms) : Ideal.Paid params 18749 89305 109415878764 [] :=
  Ideal.Paid.append (o := params) (a := 18749) (b := 40917) (c := 89305)
    (x := 54176637087) (y := 55239241677) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M8595_89305 (atoms : Atoms) : Ideal.Paid params 8595 89305 163721243703 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 18749) (c := 89305)
    (x := 54305364939) (y := 109415878764) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M18749_89305 atoms)

private theorem M89305_425493 (atoms : Atoms) : Ideal.Paid params 89305 425493 117628008278 [] :=
  Ideal.Paid.append (o := params) (a := 89305) (b := 194929) (c := 425493)
    (x := 57255097428) (y := 60372910850) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M425493_1587383 (atoms : Atoms) : Ideal.Paid params 425493 1587383 119370982555 [] :=
  Ideal.Paid.append (o := params) (a := 425493) (b := 884559) (c := 1587383)
    (x := 62829557936) (y := 56541424619) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M89305_1587383 (atoms : Atoms) : Ideal.Paid params 89305 1587383 236998990833 [] :=
  Ideal.Paid.append (o := params) (a := 89305) (b := 425493) (c := 1587383)
    (x := 117628008278) (y := 119370982555) (xs := []) (ys := [])
    (by decide) (by decide) (M89305_425493 atoms) (M425493_1587383 atoms)

private theorem M8595_1587383 (atoms : Atoms) : Ideal.Paid params 8595 1587383 400720234536 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 89305) (c := 1587383)
    (x := 163721243703) (y := 236998990833) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_89305 atoms) (M89305_1587383 atoms)

private theorem M47_1587383 (atoms : Atoms) : Ideal.Paid params 47 1587383 845697189540 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 8595) (c := 1587383)
    (x := 444976955004) (y := 400720234536) (xs := []) (ys := [])
    (by decide) (by decide) (M47_8595 atoms) (M8595_1587383 atoms)

private theorem budget : ticks 153578297488 ≤ params.sharpMainLo - ticks 845697189540 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 153578297488 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 845697189540) (amount := 153578297488)
    valid logRange (M47_1587383 atoms) budget

end Ideal.G568
