import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G393 and Blocks.VerifiedGroups.V393. -/
namespace Ideal.G393

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4800000000000000,4828800000000000,29,378477⟩
def heads : Array DesignQuote := #[
  ⟨1,4,6531735546229413665,2179453074285663129,6501587506861316218446084⟩,
  ⟨1,5,12654357096927462615,3452230788271385035,6039464865442252075468298⟩,
  ⟨2,5,16287314764168462136,3904138381102270566,5927918020961788316818488⟩,
  ⟨2,6,29680354348703883624,6134002033385682792,5578338177991763501764172⟩,
  ⟨2,7,47867114895464780467,8999897020832184701,5297479158853452966592328⟩,
  ⟨2,8,71648524381643804554,12554964088139596909,5089415320691029494695199⟩,
  ⟨3,8,108099214501325761108,16371845474787994439,5021796082309406374766925⟩,
  ⟨4,8,159964894014162697767,21117351895285320870,5005687281378278795984637⟩,
  ⟨5,8,217027891259416729558,25714757606298609011,5000933864710077215360355⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17890530550,640086596⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16700018406,561844735⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13922213208,398194149⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12533348849,326704011⟩,
  ⟨22,24,8,.progression 5,11938130435,298303401⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10902984065,252131155⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86364489560 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9648896932,201705561⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8654307436,166041961⟩,
  ⟨35,66,8,.progression 5,8369306172,156571723⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7610859363,132178165⟩,
  ⟨70,72,7,.progression 4,7175851587,118993941⟩,
  ⟨72,75,7,.progression 4,6978617511,113303282⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6443709602,98613845⟩,
  ⟨79,80,7,.progression 3,6131551027,90392052⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5713652270,79669468⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67884221898 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5239817181,68456847⟩,
  ⟨84,85,7,.progression 3,9966450138,125617915⟩,
  ⟨85,86,7,.progression 2,9411281274,113237034⟩,
  ⟨86,87,7,.progression 2,4496681189,52187049⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7876591055,82447543⟩,
  ⟨90,91,7,.progression 1,3707777114,37086083⟩,
  ⟨91,92,7,.progression 1,3653653760,36145646⟩,
  ⟨92,93,7,.progression 1,6773613212,63509134⟩,
  ⟨93,94,7,.progression 0,3236056761,29412757⟩,
  ⟨94,95,7,.progression 0,3117571989,27511124⟩,
  ⟨95,96,7,.progression 0,5979952925,51087763⟩,
  ⟨96,97,7,.progression 0,5647828351,46201904⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10433696006,80615879⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80354487633 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 0,2411283220,17661260⟩,
  ⟨129,130,6,.progression 12,6747863078,47223151⟩,
  ⟨130,131,6,.progression 12,6427408063,43313801⟩,
  ⟨131,132,6,.progression 12,2029134207,13125898⟩,
  ⟨132,133,6,.progression 12,3919335187,24720430⟩,
  ⟨133,134,6,.progression 12,5614938588,34283281⟩,
  ⟨134,135,6,.progression 12,3615459123,21553207⟩,
  ⟨135,136,6,.progression 12,1740105521,10113098⟩,
  ⟨136,137,6,.progression 12,6542819426,36582268⟩,
  ⟨137,138,6,.progression 12,1542746936,8333922⟩,
  ⟨138,139,6,.progression 12,4451108394,23532965⟩,
  ⟨139,140,6,.progression 12,4263661318,22044288⟩,
  ⟨140,141,6,.progression 12,4056126652,20475469⟩,
  ⟨141,142,6,.progression 12,3880904247,19215247⟩,
  ⟨142,143,6,.progression 12,3691181200,17918133⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61294171578 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4697822277,22230183⟩,
  ⟨144,145,6,.progression 11,5584513300,25621375⟩,
  ⟨145,146,6,.progression 11,3172489965,14102326⟩,
  ⟨146,147,6,.progression 11,3061578946,13350252⟩,
  ⟨147,148,6,.progression 11,2921539149,12440227⟩,
  ⟨148,149,6,.progression 11,2781025026,11573288⟩,
  ⟨149,150,6,.progression 11,4449368544,18196716⟩,
  ⟨150,151,6,.progression 11,5083325657,20403413⟩,
  ⟨151,152,6,.progression 11,4020067709,15858841⟩,
  ⟨152,153,6,.progression 11,3859064189,15048712⟩,
  ⟨153,154,6,.progression 11,2940985826,11339033⟩,
  ⟨154,155,6,.progression 11,4200024682,16050542⟩,
  ⟨155,156,6,.progression 11,2691698880,10233343⟩,
  ⟨156,157,6,.progression 11,4464174050,16902808⟩,
  ⟨157,158,6,.progression 10,3053773566,11436816⟩,
  ⟨158,159,6,.progression 10,3518698248,12983367⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60747921256 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3350544518,12171428⟩,
  ⟨160,161,6,.progression 10,3729004289,13376710⟩,
  ⟨161,162,6,.progression 10,4571990551,16233973⟩,
  ⟨162,163,5,.progression 10,3871849564,13644782⟩,
  ⟨163,192,5,.progression 10,2780012163,9758199⟩,
  ⟨192,193,5,.progression 10,3531122709,12372554⟩,
  ⟨193,194,5,.progression 10,3376308526,11839690⟩,
  ⟨194,195,5,.progression 10,3656722317,12855023⟩,
  ⟨195,196,5,.progression 10,2310377527,8175640⟩,
  ⟨196,197,5,.progression 10,5130991690,18321299⟩,
  ⟨197,198,5,.progression 10,3146686772,11362830⟩,
  ⟨198,199,5,.progression 10,4347468405,15903433⟩,
  ⟨199,200,5,.progression 10,3180240678,11836539⟩,
  ⟨200,201,5,.progression 10,3049028069,11538438⟩,
  ⟨201,202,5,.progression 10,3200503183,12364709⟩,
  ⟨202,256,5,.progression 10,3061892074,12087720⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56498586002 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3991403907,16139485⟩,
  ⟨257,258,5,.progression 10,2808165887,11627884⟩,
  ⟨258,260,5,.progression 10,3646075047,15558845⟩,
  ⟨260,261,5,.progression 10,3949208893,17359312⟩,
  ⟨261,262,5,.progression 10,2889407813,13094387⟩,
  ⟨262,264,5,.progression 10,2972173230,13924839⟩,
  ⟨264,265,5,.progression 10,4679129839,22640633⟩,
  ⟨265,266,5,.progression 10,2913142485,14620299⟩,
  ⟨266,267,5,.progression 10,3345534340,17402856⟩,
  ⟨267,269,5,.progression 10,2665970888,14400166⟩,
  ⟨269,270,5,.progression 10,3584987570,20051299⟩,
  ⟨270,271,5,.progression 10,3587283896,20898201⟩,
  ⟨271,273,5,.progression 10,3445878164,20821415⟩,
  ⟨273,274,5,.progression 10,3594459220,22640645⟩,
  ⟨274,275,4,.progression 10,3296841565,21647175⟩,
  ⟨275,277,4,.progression 10,3296105487,22553136⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 54951148808 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3282261196,23469564⟩,
  ⟨278,279,4,.progression 10,3268968105,24399222⟩,
  ⟨279,281,4,.progression 10,3603829015,28157745⟩,
  ⟨281,282,4,.progression 10,2997276137,24418431⟩,
  ⟨282,283,4,.progression 10,3530109168,30086633⟩,
  ⟨283,284,4,.progression 10,3280846308,29188120⟩,
  ⟨284,286,4,.progression 10,3354419517,31124878⟩,
  ⟨286,287,4,.progression 10,3697157830,35920404⟩,
  ⟨287,288,3,.progression 9,3165778046,32159513⟩,
  ⟨288,290,3,.progression 9,3568183185,37838389⟩,
  ⟨290,291,3,.progression 9,2820753069,31234101⟩,
  ⟨291,320,3,.progression 9,3765139267,43582105⟩,
  ⟨320,322,3,.progression 9,3132045430,37952199⟩,
  ⟨322,323,3,.geometry,3155878627,37256439⟩,
  ⟨323,325,3,.geometry,3743316092,41825534⟩,
  ⟨325,326,3,.geometry,3647497316,38441530⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 54540513115 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3432388141,34241255⟩,
  ⟨327,328,3,.geometry,3230745509,30510767⟩,
  ⟨328,330,2,.geometry,3276918033,29359739⟩,
  ⟨330,331,2,.geometry,3307628004,28072876⟩,
  ⟨331,332,2,.geometry,3218950367,25872271⟩,
  ⟨332,334,2,.geometry,3668510648,27964366⟩,
  ⟨334,335,2,.geometry,3411836091,24646956⟩,
  ⟨335,336,2,.geometry,3316218468,22686377⟩,
  ⟨336,340,1,.geometry,3220825006,20856961⟩,
  ⟨340,341,1,.geometry,3667697099,22524942⟩,
  ⟨341,345,1,.geometry,3512499474,20433100⟩,
  ⟨345,349,1,.geometry,3157202164,17375477⟩,
  ⟨349,352,1,.geometry,3421016316,17843338⟩,
  ⟨352,384,1,.geometry,3469999700,17146249⟩,
  ⟨384,389,1,.geometry,3175897130,14809314⟩,
  ⟨389,394,1,.geometry,3501962872,15482034⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54360121044 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3554260773,14830153⟩,
  ⟨398,402,1,.geometry,3570575009,14083873⟩,
  ⟨402,407,1,.geometry,3517382639,13098469⟩,
  ⟨407,411,0,.geometry,3263341043,11504782⟩,
  ⟨411,418,0,.geometry,3487833111,11640233⟩,
  ⟨418,452,0,.geometry,3316928587,10500569⟩,
  ⟨452,458,0,.geometry,3665858172,10981604⟩,
  ⟨458,463,0,.geometry,3313684165,9394533⟩,
  ⟨463,470,0,.geometry,3390343284,9101073⟩,
  ⟨470,475,0,.geometry,3816022612,9683862⟩,
  ⟨475,482,0,.geometry,3441518548,8260129⟩,
  ⟨482,516,0,.geometry,3508629676,7957398⟩,
  ⟨516,522,0,.geometry,3429095531,7357218⟩,
  ⟨522,528,0,.geometry,3466171622,7030608⟩,
  ⟨528,533,0,.geometry,3825160433,7321858⟩,
  ⟨533,540,0,.geometry,3372649217,6095328⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56098296112 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3464230846,5912861⟩,
  ⟨546,581,0,.geometry,3641896347,5864387⟩,
  ⟨581,589,12,.geometry,3651611012,5559145⟩,
  ⟨589,596,12,.geometry,3572360024,5149098⟩,
  ⟨596,604,12,.geometry,3711124294,5063640⟩,
  ⟨604,611,12,.geometry,3656098825,4725992⟩,
  ⟨611,647,12,.geometry,3515964679,4296868⟩,
  ⟨647,654,12,.geometry,3589054895,4150807⟩,
  ⟨654,662,12,.geometry,3542303100,3876756⟩,
  ⟨662,674,12,.geometry,3773267887,3902581⟩,
  ⟨674,716,12,.geometry,3643511931,3559940⟩,
  ⟨716,728,12,.geometry,3745956410,3456238⟩,
  ⟨728,769,12,.geometry,3692634709,3218625⟩,
  ⟨769,782,12,.geometry,3656687130,3007080⟩,
  ⟨782,795,12,.geometry,3831446484,2973208⟩,
  ⟨795,837,12,.geometry,3731818833,2732578⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 58487417210 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3767559495,2600839⟩,
  ⟨852,866,12,.geometry,3795962812,2468470⟩,
  ⟨866,910,12,.geometry,3802971706,2329346⟩,
  ⟨910,924,12,.geometry,3814063214,2199553⟩,
  ⟨924,968,12,.geometry,3966576006,2153303⟩,
  ⟨968,981,12,.geometry,3919802517,2000882⟩,
  ⟨981,1024,12,.geometry,4008162461,1922999⟩,
  ⟨1024,1037,12,.geometry,3911461545,1764489⟩,
  ⟨1037,1051,12,.geometry,4146855559,1755936⟩,
  ⟨1051,1097,12,.geometry,4013921065,1595700⟩,
  ⟨1097,1155,12,.geometry,4029701420,1503314⟩,
  ⟨1155,1158,12,.geometry,297334958,107001⟩,
  ⟨1158,1182,12,.off,3916102088,0⟩,
  ⟨1182,1238,11,.off,4213125450,0⟩,
  ⟨1238,1291,11,.off,4263001692,0⟩,
  ⟨1291,1345,11,.off,4212125381,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 60101129201 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4366364466,0⟩,
  ⟨1372,1377,11,.off,4295700836,0⟩,
  ⟨1377,1410,11,.off,4296739107,0⟩,
  ⟨1410,1415,11,.off,4432004744,0⟩,
  ⟨1415,1420,11,.off,4353558028,0⟩,
  ⟨1420,1425,11,.off,4505972079,0⟩,
  ⟨1425,1429,11,.off,4439479220,0⟩,
  ⟨1429,1433,11,.off,4468938920,0⟩,
  ⟨1433,1439,11,.off,4658769629,0⟩,
  ⟨1439,1443,11,.off,4718485558,0⟩,
  ⟨1443,1476,11,.off,4705653712,0⟩,
  ⟨1476,1480,11,.off,4741055293,0⟩,
  ⟨1480,1483,11,.off,2805060001,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 378477 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 378477 56787781593 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148238709531 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67884221898) (y := 80354487633) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234603199091 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86364489560) (y := 148238709531) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117246507258 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60747921256) (y := 56498586002) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178540678836 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61294171578) (y := 117246507258) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413143877927 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234603199091) (y := 178540678836) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 108900634159 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 54540513115) (y := 54360121044) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 163851782967 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 54951148808) (y := 108900634159) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 114585713322 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56098296112) (y := 58487417210) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_378477 (atoms : Atoms) : Ideal.Paid params 98458 378477 116888910794 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 378477)
    (x := 60101129201) (y := 56787781593) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_378477 (atoms : Atoms) : Ideal.Paid params 20670 378477 231474624116 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 378477)
    (x := 114585713322) (y := 116888910794) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_378477 atoms)

private theorem M1996_378477 (atoms : Atoms) : Ideal.Paid params 1996 378477 395326407083 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 378477)
    (x := 163851782967) (y := 231474624116) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_378477 atoms)

private theorem M29_378477 (atoms : Atoms) : Ideal.Paid params 29 378477 808470285010 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 378477)
    (x := 413143877927) (y := 395326407083) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_378477 atoms)

private theorem budget : ticks 191474255761 ≤ params.sharpMainLo - ticks 808470285010 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 191474255761 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 808470285010) (amount := 191474255761)
    valid logRange (M29_378477 atoms) budget

end Ideal.G393
