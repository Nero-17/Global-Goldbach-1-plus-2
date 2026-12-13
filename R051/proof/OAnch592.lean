import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G592 and Blocks.VerifiedGroups.V592. -/
namespace Ideal.G592

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨273713810081054720,284662362484296908,47,2212243⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1002797580112799600,334605121121779444,7537584585079494293877205⟩,
  ⟨1,5,1942785207200958803,530010998942241192,7001824896434138081812404⟩,
  ⟨2,5,2500542470663486115,599391063426809633,6872503592278362444417452⟩,
  ⟨2,6,4556735625932732210,941735574653275904,6467219862290172723652915⟩,
  ⟨2,7,7348894210036508890,1381728135498450448,6141607292897951922354910⟩,
  ⟨2,8,10999982215849129535,1927527290656829050,5900389470698298988317898⟩,
  ⟨2,9,15634184724059021212,2585105993033189358,5727056335872625218298388⟩,
  ⟨2,10,21170792990681293530,3348809647613584813,5577155189668683244544341⟩,
  ⟨2,11,27773809998550330804,4226114223426589880,5461474803843191764325132⟩,
  ⟨2,12,35417986687735508645,5214954861362238082,5364290383608594555559717⟩,
  ⟨2,13,44066623255452228532,6313543154925955164,5277672016058988272058069⟩,
  ⟨3,13,73728783457809081750,9203247211055804712,5101274595755530407099598⟩,
  ⟨4,13,128876967805235941664,13943740467850081488,5045704622351546396861512⟩,
  ⟨5,13,221386940214874033079,21008869590468203525,5020090148385683263438746⟩,
  ⟨6,13,373710286539827665392,31360752510100638139,5009088210502352081434885⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨26,27,14,.progression 11,10938505093,250334267⟩,
  ⟨27,28,15,.geometry,0,0⟩,
  ⟨28,29,15,.geometry,0,0⟩,
  ⟨29,31,14,.progression 11,9682445223,199707905⟩,
  ⟨31,32,15,.geometry,0,0⟩,
  ⟨32,33,15,.geometry,0,0⟩,
  ⟨33,35,13,.progression 10,8685885588,163738906⟩,
  ⟨35,66,13,.progression 10,8399775270,153871900⟩,
  ⟨66,67,15,.geometry,0,0⟩,
  ⟨67,70,13,.progression 10,7638784172,129107689⟩,
  ⟨70,72,13,.progression 9,7202523733,115889492⟩,
  ⟨72,75,13,.progression 9,7004721651,110104655⟩,
  ⟨75,76,15,.geometry,0,0⟩,
  ⟨76,79,13,.progression 8,6468273255,95121858⟩,
  ⟨79,80,13,.progression 8,6155215634,86806793⟩,
  ⟨80,81,15,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 89 47 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 47 89 73480813084 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨81,82,13,.progression 8,5736113210,76283311⟩,
  ⟨82,83,15,.geometry,0,0⟩,
  ⟨83,84,13,.progression 7,5260913245,65057738⟩,
  ⟨84,85,13,.progression 7,10007163921,118765161⟩,
  ⟨85,86,13,.progression 7,9450395685,107101483⟩,
  ⟨86,87,13,.progression 6,4515636365,49291498⟩,
  ⟨87,88,15,.geometry,0,0⟩,
  ⟨88,89,15,.geometry,0,0⟩,
  ⟨89,90,13,.progression 5,7911283489,77477715⟩,
  ⟨90,91,13,.progression 5,3724459019,34678858⟩,
  ⟨91,92,13,.progression 5,3670179668,33755686⟩,
  ⟨92,93,13,.progression 5,6805126813,58887108⟩,
  ⟨93,94,13,.progression 5,3251379017,27149401⟩,
  ⟨94,95,13,.progression 4,3132552676,25418120⟩,
  ⟨95,96,13,.progression 4,6009178573,47108051⟩,
  ⟨96,97,13,.progression 4,5676096404,42477062⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 182 89 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 89 182 75913929277 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨97,98,15,.geometry,0,0⟩,
  ⟨98,99,13,.progression 4,10487746432,73774991⟩,
  ⟨99,128,15,.geometry,0,0⟩,
  ⟨128,129,12,.progression 3,2423454463,16064355⟩,
  ⟨129,130,12,.progression 3,6782009712,42518976⟩,
  ⟨130,131,12,.progression 3,6459991623,38986755⟩,
  ⟨131,132,12,.progression 3,2039441888,11809879⟩,
  ⟨132,133,12,.progression 3,3939271064,22235545⟩,
  ⟨133,134,12,.progression 2,5643549752,30705630⟩,
  ⟨134,135,12,.progression 2,3633906719,19213332⟩,
  ⟨135,136,12,.progression 2,1748997560,8965854⟩,
  ⟨136,137,12,.progression 1,6576335867,32114873⟩,
  ⟨137,138,12,.progression 1,1550668482,7227560⟩,
  ⟨138,139,12,.progression 1,4473999547,20231153⟩,
  ⟨139,140,12,.progression 1,4285626795,18758428⟩,
  ⟨140,141,12,.progression 1,4077065568,17204398⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 388 182 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 182 388 64481877201 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨141,142,12,.progression 1,3900974796,15954217⟩,
  ⟨142,143,12,.progression 0,3710309779,14608002⟩,
  ⟨143,144,12,.progression 0,4722213793,17912010⟩,
  ⟨144,145,12,.progression 0,5613567920,20474823⟩,
  ⟨145,146,12,.progression 0,3189032039,11160537⟩,
  ⟨146,147,12,.progression 0,3077565265,10494250⟩,
  ⟨147,148,12,.progression 0,2936822444,9687259⟩,
  ⟨148,149,12,.progression 0,2795601069,8917470⟩,
  ⟨149,150,12,.progression 18,4472724978,13884673⟩,
  ⟨150,151,12,.progression 18,5110058614,15244210⟩,
  ⟨151,152,12,.progression 18,4041248737,11568655⟩,
  ⟨152,153,11,.progression 18,3877964600,10762812⟩,
  ⟨153,154,11,.progression 18,2953641510,7911994⟩,
  ⟨154,155,11,.progression 18,4215433984,10908948⟩,
  ⟨155,156,11,.progression 18,2700135320,6803478⟩,
  ⟨156,157,11,.progression 18,4474748717,10891760⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 835 388 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 388 835 61989228663 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨157,158,11,.progression 18,3059023658,7252048⟩,
  ⟨158,159,11,.progression 18,3522500864,8156754⟩,
  ⟨159,160,11,.progression 18,3351457067,7557655⟩,
  ⟨160,161,11,.progression 18,3726963149,8208586⟩,
  ⟨161,162,11,.progression 18,4565511412,9839170⟩,
  ⟨162,163,11,.progression 18,3863504772,8162570⟩,
  ⟨163,192,11,.progression 17,2773372732,5703010⟩,
  ⟨192,193,11,.progression 17,3521724022,7022327⟩,
  ⟨193,194,11,.progression 17,3366422209,6534359⟩,
  ⟨194,195,11,.progression 17,3645149070,6923644⟩,
  ⟨195,196,11,.progression 17,2302250671,4250620⟩,
  ⟨196,197,11,.progression 17,5111177220,9213630⟩,
  ⟨197,198,11,.progression 17,3133443895,5532686⟩,
  ⟨198,199,11,.progression 17,4327672124,7508410⟩,
  ⟨199,200,11,.progression 17,3164450464,5395591⟩,
  ⟨200,201,11,.progression 17,3032780485,5106932⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1811 835 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 835 1811 56579771806 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨201,202,11,.progression 17,3182087569,5296698⟩,
  ⟨202,256,11,.progression 17,3042977208,5021600⟩,
  ⟨256,257,11,.progression 17,3964937165,6501067⟩,
  ⟨257,258,11,.progression 17,2788313893,4554543⟩,
  ⟨258,260,11,.progression 16,3618308359,5809139⟩,
  ⟨260,261,11,.progression 16,3917030934,6179534⟩,
  ⟨261,262,11,.progression 16,2864285171,4451643⟩,
  ⟨262,264,11,.progression 16,2944555480,4516424⟩,
  ⟨264,265,11,.progression 16,4632918841,7034931⟩,
  ⟨265,266,11,.progression 16,2882422208,4339951⟩,
  ⟨266,267,11,.progression 16,3308023251,4953117⟩,
  ⟨267,269,11,.progression 16,2634174366,3931665⟩,
  ⟨269,270,11,.progression 16,3539808194,5279873⟩,
  ⟨270,271,10,.progression 16,3533120702,5288424⟩,
  ⟨271,273,10,.progression 16,3385811299,5095558⟩,
  ⟨273,274,10,.progression 16,3522017387,5346466⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3942 1811 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1811 3942 53844392660 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨274,275,10,.progression 16,3225525843,4949094⟩,
  ⟨275,277,10,.progression 16,3221926718,5006004⟩,
  ⟨277,278,10,.progression 16,3205225160,5058175⟩,
  ⟨278,279,10,.progression 16,3189057868,5119882⟩,
  ⟨279,281,9,.progression 16,3510711382,5754234⟩,
  ⟨281,282,9,.progression 16,2914512884,4879247⟩,
  ⟨282,283,9,.progression 16,3425619461,5878064⟩,
  ⟨283,284,9,.progression 16,3177296289,5590535⟩,
  ⟨284,286,9,.progression 16,3241849927,5854850⟩,
  ⟨286,287,8,.progression 16,3561804352,6634693⟩,
  ⟨287,288,8,.progression 16,3041900446,5852729⟩,
  ⟨288,290,8,.progression 16,3425379627,6804190⟩,
  ⟨290,291,8,.progression 16,2705237115,5554610⟩,
  ⟨291,320,8,.progression 16,3607213545,7669939⟩,
  ⟨320,322,7,.progression 16,2997309608,6613429⟩,
  ⟨322,323,7,.progression 16,3013886912,6896982⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 8595 3942 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3942 8595 51558573794 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨323,325,7,.progression 16,3566842412,8487297⟩,
  ⟨325,326,7,.progression 16,3466901892,8604203⟩,
  ⟨326,327,7,.progression 16,3254530990,8407221⟩,
  ⟨327,328,7,.progression 16,3055655832,8218477⟩,
  ⟨328,330,7,.progression 16,3098346090,8679688⟩,
  ⟨330,331,7,.progression 16,3127998980,9144003⟩,
  ⟨331,332,6,.progression 16,3044754038,9292189⟩,
  ⟨332,334,6,.progression 16,3466337109,11046576⟩,
  ⟨334,335,6,.progression 16,3220231469,10724041⟩,
  ⟨335,336,6,.progression 16,3126324977,10886793⟩,
  ⟨336,340,6,.progression 16,3033824480,11054426⟩,
  ⟨340,341,6,.progression 16,3453468201,13150766⟩,
  ⟨341,345,5,.progression 16,3305870133,13169182⟩,
  ⟨345,349,5,.progression 16,2965869733,12387784⟩,
  ⟨349,352,5,.progression 16,3207601559,14024013⟩,
  ⟨352,384,5,.progression 15,3247082554,14830289⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 18749 8595 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 8595 18749 51813747397 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨384,389,5,.progression 15,2965320981,14188385⟩,
  ⟨389,394,5,.progression 15,3262892516,16294088⟩,
  ⟨394,398,5,.progression 15,3303795403,17279986⟩,
  ⟨398,402,5,.progression 15,3311066769,18112007⟩,
  ⟨402,407,5,.geometry,3253527852,16899897⟩,
  ⟨407,411,5,.geometry,3012230416,14843690⟩,
  ⟨411,418,5,.geometry,3221864697,15018451⟩,
  ⟨418,452,4,.geometry,3062804370,13548035⟩,
  ⟨452,458,4,.geometry,3381053079,14168675⟩,
  ⟨458,463,4,.geometry,3052543421,12121005⟩,
  ⟨463,470,4,.geometry,3119273091,11742377⟩,
  ⟨470,475,4,.geometry,3506247591,12494302⟩,
  ⟨475,482,4,.geometry,3157819092,10657375⟩,
  ⟨482,516,4,.geometry,3214757369,10266785⟩,
  ⟨516,522,4,.geometry,3137291631,9492421⟩,
  ⟨522,528,4,.geometry,3166360152,9071021⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 40917 18749 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 18749 40917 51345046930 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨528,533,4,.geometry,3488592906,9446797⟩,
  ⟨533,540,3,.geometry,3068830761,7864305⟩,
  ⟨540,546,3,.geometry,3139158309,7628882⟩,
  ⟨546,581,3,.geometry,3285842997,7566339⟩,
  ⟨581,589,3,.geometry,3287758155,7172510⟩,
  ⟨589,596,3,.geometry,3215910181,6643458⟩,
  ⟨596,604,3,.geometry,3340284268,6533198⟩,
  ⟨604,611,3,.geometry,3290198945,6097558⟩,
  ⟨611,647,3,.geometry,3163501249,5543893⟩,
  ⟨647,654,3,.geometry,3228642217,5355443⟩,
  ⟨654,662,3,.geometry,3185938590,5001857⟩,
  ⟨662,674,2,.geometry,3385662494,5035175⟩,
  ⟨674,716,2,.geometry,3258865282,4593094⟩,
  ⟨716,728,2,.geometry,3339423791,4459294⟩,
  ⟨728,769,2,.geometry,3280726002,4152721⟩,
  ⟨769,782,2,.geometry,3237148653,3879781⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 89305 40917 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 40917 89305 52293459105 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨782,795,2,.geometry,3379357439,3836077⟩,
  ⟨795,837,1,.geometry,3278702081,3525612⟩,
  ⟨837,852,1,.geometry,3294060795,3355639⟩,
  ⟨852,866,1,.geometry,3302103406,3184853⟩,
  ⟨866,910,1,.geometry,3290947119,3005352⟩,
  ⟨910,924,1,.geometry,3282735620,2837890⟩,
  ⟨924,968,1,.geometry,3395017149,2778216⟩,
  ⟨968,981,1,.geometry,3335494725,2581559⟩,
  ⟨981,1024,1,.geometry,3390226769,2481072⟩,
  ⟨1024,1037,1,.geometry,3288242525,2276559⟩,
  ⟨1037,1051,1,.geometry,3463766843,2265523⟩,
  ⟨1051,1097,1,.geometry,3330812468,2058783⟩,
  ⟨1097,1155,0,.geometry,3319833243,1939584⟩,
  ⟨1155,1182,0,.geometry,3435233176,1900362⟩,
  ⟨1182,1238,0,.geometry,3406600406,1785081⟩,
  ⟨1238,1291,0,.geometry,3434241648,1704801⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 194929 89305 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 89305 194929 53668892375 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1291,1345,0,.geometry,3380156301,1588242⟩,
  ⟨1345,1372,0,.geometry,3489918061,1551815⟩,
  ⟨1372,1377,0,.geometry,3419072093,1437552⟩,
  ⟨1377,1410,0,.geometry,3405445356,1355342⟩,
  ⟨1410,1415,0,.geometry,3496879492,1315033⟩,
  ⟨1415,1420,0,.geometry,3419356653,1216006⟩,
  ⟨1420,1425,0,.geometry,3522259484,1183443⟩,
  ⟨1425,1429,0,.geometry,3453375705,1096228⟩,
  ⟨1429,1433,0,.geometry,3458724607,1036579⟩,
  ⟨1433,1439,0,.geometry,3586888289,1014602⟩,
  ⟨1439,1443,0,.geometry,3613461949,964468⟩,
  ⟨1443,1476,18,.geometry,3575207749,901733⟩,
  ⟨1476,1480,18,.geometry,3565765302,851694⟩,
  ⟨1480,1485,18,.geometry,3528293508,797604⟩,
  ⟨1485,1490,18,.geometry,3558374530,761825⟩,
  ⟨1490,1495,18,.geometry,3630833612,735146⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 425493 194929 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 194929 425493 56121820003 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1495,1499,18,.geometry,3636334220,696450⟩,
  ⟨1499,1539,18,.geometry,3572286108,646821⟩,
  ⟨1539,1544,18,.geometry,3654292341,625722⟩,
  ⟨1544,1549,18,.geometry,3667183203,593281⟩,
  ⟨1549,1554,18,.geometry,3676901523,561961⟩,
  ⟨1554,1600,18,.geometry,3660483021,528088⟩,
  ⟨1600,1605,18,.geometry,3732117517,508317⟩,
  ⟨1605,1610,18,.geometry,3712746050,477223⟩,
  ⟨1610,1614,18,.geometry,3459444773,420068⟩,
  ⟨1614,1615,18,.off,269618606,0⟩,
  ⟨1615,1666,18,.off,3781633114,0⟩,
  ⟨1666,1671,18,.off,3818736737,0⟩,
  ⟨1671,1676,18,.off,3807847676,0⟩,
  ⟨1676,1729,18,.off,3885379795,0⟩,
  ⟨1729,1734,18,.off,3891554985,0⟩,
  ⟨1734,1739,18,.off,3937165773,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 884559 425493 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 425493 884559 56168783373 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1739,1795,18,.off,3959707128,0⟩,
  ⟨1795,1800,18,.off,3990550808,0⟩,
  ⟨1800,1856,18,.off,4037993834,0⟩,
  ⟨1856,1861,18,.off,4053105940,0⟩,
  ⟨1861,1920,18,.off,4161776518,0⟩,
  ⟨1920,1925,18,.off,4227308445,0⟩,
  ⟨1925,1985,17,.off,4190773530,0⟩,
  ⟨1985,1991,17,.off,4270142443,0⟩,
  ⟨1991,2051,17,.off,4266304326,0⟩,
  ⟨2051,2058,17,.off,4330792262,0⟩,
  ⟨2058,2122,17,.off,4379947018,0⟩,
  ⟨2122,2180,17,.off,4332743146,0⟩,
  ⟨2180,2184,17,.off,4427174651,0⟩,
  ⟨2184,2244,17,.off,4452088714,0⟩,
  ⟨2244,2306,17,.off,4486445822,0⟩,
  ⟨2306,2369,17,.off,4580276429,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1930871 884559 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 884559 1930871 68147131014 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2369,2433,17,.off,4586692481,0⟩,
  ⟨2433,2497,17,.off,4634801336,0⟩,
  ⟨2497,3526,17,.off,3699541787,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 2212243 1930871 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 1930871 2212243 12921035604 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M89_388 (atoms : Atoms) : Ideal.Paid params 89 388 140395806478 [] :=
  Ideal.Paid.append (o := params) (a := 89) (b := 182) (c := 388)
    (x := 75913929277) (y := 64481877201) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M47_388 (atoms : Atoms) : Ideal.Paid params 47 388 213876619562 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 89) (c := 388)
    (x := 73480813084) (y := 140395806478) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M89_388 atoms)

private theorem M388_1811 (atoms : Atoms) : Ideal.Paid params 388 1811 118569000469 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 835) (c := 1811)
    (x := 61989228663) (y := 56579771806) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1811_8595 (atoms : Atoms) : Ideal.Paid params 1811 8595 105402966454 [] :=
  Ideal.Paid.append (o := params) (a := 1811) (b := 3942) (c := 8595)
    (x := 53844392660) (y := 51558573794) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M388_8595 (atoms : Atoms) : Ideal.Paid params 388 8595 223971966923 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 1811) (c := 8595)
    (x := 118569000469) (y := 105402966454) (xs := []) (ys := [])
    (by decide) (by decide) (M388_1811 atoms) (M1811_8595 atoms)

private theorem M47_8595 (atoms : Atoms) : Ideal.Paid params 47 8595 437848586485 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 388) (c := 8595)
    (x := 213876619562) (y := 223971966923) (xs := []) (ys := [])
    (by decide) (by decide) (M47_388 atoms) (M388_8595 atoms)

private theorem M8595_40917 (atoms : Atoms) : Ideal.Paid params 8595 40917 103158794327 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 18749) (c := 40917)
    (x := 51813747397) (y := 51345046930) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M40917_194929 (atoms : Atoms) : Ideal.Paid params 40917 194929 105962351480 [] :=
  Ideal.Paid.append (o := params) (a := 40917) (b := 89305) (c := 194929)
    (x := 52293459105) (y := 53668892375) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M8595_194929 (atoms : Atoms) : Ideal.Paid params 8595 194929 209121145807 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 40917) (c := 194929)
    (x := 103158794327) (y := 105962351480) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_40917 atoms) (M40917_194929 atoms)

private theorem M194929_884559 (atoms : Atoms) : Ideal.Paid params 194929 884559 112290603376 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 425493) (c := 884559)
    (x := 56121820003) (y := 56168783373) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M884559_2212243 (atoms : Atoms) : Ideal.Paid params 884559 2212243 81068166618 [] :=
  Ideal.Paid.append (o := params) (a := 884559) (b := 1930871) (c := 2212243)
    (x := 68147131014) (y := 12921035604) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M194929_2212243 (atoms : Atoms) : Ideal.Paid params 194929 2212243 193358769994 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 884559) (c := 2212243)
    (x := 112290603376) (y := 81068166618) (xs := []) (ys := [])
    (by decide) (by decide) (M194929_884559 atoms) (M884559_2212243 atoms)

private theorem M8595_2212243 (atoms : Atoms) : Ideal.Paid params 8595 2212243 402479915801 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 194929) (c := 2212243)
    (x := 209121145807) (y := 193358769994) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_194929 atoms) (M194929_2212243 atoms)

private theorem M47_2212243 (atoms : Atoms) : Ideal.Paid params 47 2212243 840328502286 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 8595) (c := 2212243)
    (x := 437848586485) (y := 402479915801) (xs := []) (ys := [])
    (by decide) (by decide) (M47_8595 atoms) (M8595_2212243 atoms)

private theorem budget : ticks 159233561468 ≤ params.sharpMainLo - ticks 840328502286 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 159233561468 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 840328502286) (amount := 159233561468)
    valid logRange (M47_2212243 atoms) budget

end Ideal.G592
