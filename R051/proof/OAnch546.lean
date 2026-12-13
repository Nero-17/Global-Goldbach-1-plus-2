import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G546 and Blocks.VerifiedGroups.V546. -/
namespace Ideal.G546

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨36832722944000000,38600693645312000,43,1080924⟩
def heads : Array DesignQuote := #[
  ⟨1,4,2668574847950910464,890427555086663791,7358118338535808940480690⟩,
  ⟨1,5,5170004179518715149,1410427898936487133,6835114829179097030495543⟩,
  ⟨2,5,6654268634772322715,1595057234505637893,6708872602782649328085335⟩,
  ⟨2,6,12126065929265981819,2506080308829050304,6313238482558067689281915⟩,
  ⟨2,7,19556363021800020460,3676957487565057020,5995378591095583295713356⟩,
  ⟨2,8,29272383137588501684,5129399714589921095,5759904048677533928717693⟩,
  ⟨2,9,41604598977294820876,6879301791016723185,5590697892031367533522934⟩,
  ⟨2,10,56338234206084941961,8911616107303823357,5444365819681013891086315⟩,
  ⟨2,11,73909722128429329042,11246237185094225503,5331439727941179739227957⟩,
  ⟨2,12,94251871824194581883,13877670166919156120,5236569221789424415184553⟩,
  ⟨3,12,155898201399485031743,19952424975875497309,5082483717400308837386613⟩,
  ⟨4,12,267711348887350344208,29657761490640588033,5035360548523434195398151⟩,
  ⟨5,12,449159087235187873067,43629245034930116092,5014491051180520547832673⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨23,24,12,.progression 9,12000199439,309694248⟩,
  ⟨24,25,13,.geometry,0,0⟩,
  ⟨25,27,12,.progression 9,10962417137,262205381⟩,
  ⟨27,28,13,.geometry,0,0⟩,
  ⟨28,29,13,.geometry,0,0⟩,
  ⟨29,31,12,.progression 8,9705157679,209684148⟩,
  ⟨31,32,13,.geometry,0,0⟩,
  ⟨32,33,13,.geometry,0,0⟩,
  ⟨33,35,12,.progression 7,8708074030,171937865⟩,
  ⟨35,66,12,.progression 7,8422364572,161775833⟩,
  ⟨66,67,13,.geometry,0,0⟩,
  ⟨67,70,12,.progression 7,7662445173,136275571⟩,
  ⟨70,72,12,.progression 6,7226807057,122472450⟩,
  ⟨72,75,12,.progression 6,7029293074,116451757⟩,
  ⟨75,76,13,.geometry,0,0⟩,
  ⟨76,79,12,.progression 5,6493629703,100901508⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 81 43 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 43 81 79801786625 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨79,80,12,.progression 5,6181037944,92138877⟩,
  ⟨80,81,13,.geometry,0,0⟩,
  ⟨81,82,11,.progression 5,5761937943,81050011⟩,
  ⟨82,83,13,.geometry,0,0⟩,
  ⟨83,84,11,.progression 5,5285369050,69451334⟩,
  ⟨84,85,11,.progression 4,10054599276,127172614⟩,
  ⟨85,86,11,.progression 4,9496238093,114636074⟩,
  ⟨86,87,11,.progression 4,4537960242,52833639⟩,
  ⟨87,88,13,.geometry,0,0⟩,
  ⟨88,89,13,.geometry,0,0⟩,
  ⟨89,90,11,.progression 4,7952759272,83728561⟩,
  ⟨90,91,11,.progression 3,3744546451,37575972⟩,
  ⟨91,92,11,.progression 3,3690115632,36589553⟩,
  ⟨92,93,11,.progression 3,6843503283,63965018⟩,
  ⟨93,94,11,.progression 3,3270147550,29531935⟩,
  ⟨94,95,11,.progression 3,3150992883,27688354⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 166 81 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 81 166 70785569561 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨95,96,11,.progression 2,6045354749,51360031⟩,
  ⟨96,97,11,.progression 2,5711359478,46303285⟩,
  ⟨97,98,13,.geometry,0,0⟩,
  ⟨98,99,11,.progression 1,10555925056,80366391⟩,
  ⟨99,128,13,.geometry,0,0⟩,
  ⟨128,129,11,.progression 1,2440782785,17456921⟩,
  ⟨129,130,11,.progression 1,6835330886,46391460⟩,
  ⟨130,131,11,.progression 1,6514207913,42670585⟩,
  ⟨131,132,11,.progression 1,2057834926,12974949⟩,
  ⟨132,133,11,.progression 0,3976456610,24393534⟩,
  ⟨133,134,11,.progression 0,5700094797,33707822⟩,
  ⟨134,135,11,.progression 0,3671979241,21129481⟩,
  ⟨135,136,10,.progression 0,1767698867,9880576⟩,
  ⟨136,137,10,.progression 0,6648231900,35529424⟩,
  ⟨137,138,10,.progression 0,1567996912,8044398⟩,
  ⟨138,139,10,.progression 0,4524758429,22615765⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 353 166 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 166 353 68470837171 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨139,140,10,.progression 0,4335090963,21076881⟩,
  ⟨140,141,10,.progression 16,4125100237,19279815⟩,
  ⟨141,142,10,.progression 16,3947806382,17828379⟩,
  ⟨142,143,10,.progression 16,3755842808,16331788⟩,
  ⟨143,144,10,.progression 16,4781398503,20096664⟩,
  ⟨144,145,10,.progression 16,5685593382,23067294⟩,
  ⟨145,146,10,.progression 16,3231041252,12635355⟩,
  ⟨146,147,10,.progression 16,3118827299,11921614⟩,
  ⟨147,148,10,.progression 16,2977144142,11057515⟩,
  ⟨148,149,10,.progression 16,2834983587,10233734⟩,
  ⟨149,150,10,.progression 16,4537127171,16017730⟩,
  ⟨150,151,10,.progression 16,5185646367,17857833⟩,
  ⟨151,152,10,.progression 16,4102815839,13791667⟩,
  ⟨152,153,10,.progression 16,3939938371,13019070⟩,
  ⟨153,154,10,.progression 15,3003985771,9656214⟩,
  ⟨154,155,10,.progression 15,4292072863,13366001⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 759 353 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 353 759 64101652491 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨155,156,10,.progression 15,2751810948,8363839⟩,
  ⟨156,157,10,.progression 15,4566526210,13455071⟩,
  ⟨157,158,10,.progression 15,3125328189,8996293⟩,
  ⟨158,159,10,.progression 15,3602887756,10160570⟩,
  ⟨159,160,10,.progression 15,3432806090,9463929⟩,
  ⟨160,161,10,.progression 15,3822918570,10334037⟩,
  ⟨161,162,10,.progression 15,4690201519,12456911⟩,
  ⟨162,163,10,.progression 15,3975496890,10396273⟩,
  ⟨163,192,10,.progression 15,2858118534,7387087⟩,
  ⟨192,193,10,.progression 15,3635804141,9297767⟩,
  ⟨193,194,10,.progression 15,3481479073,8836373⟩,
  ⟨194,195,10,.progression 15,3775497708,9537861⟩,
  ⟨195,196,10,.progression 14,2389985581,5954326⟩,
  ⟨196,197,10,.progression 14,5317637733,12984623⟩,
  ⟨197,198,9,.progression 14,3262476831,7844170⟩,
  ⟨198,199,9,.progression 14,4509061874,10708321⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1643 759 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 759 1643 59354215098 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨199,200,9,.progression 14,3299853646,7748387⟩,
  ⟨200,201,9,.progression 14,3164890231,7377688⟩,
  ⟨201,202,9,.progression 14,3323568125,7703886⟩,
  ⟨202,256,9,.progression 14,3180999286,7351654⟩,
  ⟨256,257,9,.progression 14,4148575104,9582004⟩,
  ⟨257,258,9,.progression 14,2920035117,6755182⟩,
  ⟨258,260,9,.progression 14,3793402087,8815955⟩,
  ⟨260,261,8,.progression 14,4109904672,9619113⟩,
  ⟨261,262,8,.progression 14,3005964043,7105086⟩,
  ⟨262,264,8,.progression 14,3090927734,7399278⟩,
  ⟨264,265,8,.progression 14,4864333111,11808872⟩,
  ⟨265,266,8,.progression 14,3027196081,7479758⟩,
  ⟨266,267,8,.progression 14,3475087003,8750299⟩,
  ⟨267,269,7,.progression 14,2766804526,7120563⟩,
  ⟨269,270,7,.progression 14,3715447704,9774921⟩,
  ⟨270,271,7,.progression 14,3711696207,10033589⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3577 1643 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1643 3577 55733110912 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨271,273,7,.progression 14,3559974841,9872023⟩,
  ⟨273,274,7,.progression 14,3706888526,10594865⟩,
  ⟨274,275,7,.progression 14,3398234583,10012931⟩,
  ⟨275,277,7,.progression 14,3397873638,10323979⟩,
  ⟨277,278,7,.progression 14,3384035515,10634741⟩,
  ⟨278,279,6,.progression 14,3369210588,10956303⟩,
  ⟨279,281,6,.progression 14,3709789309,12533080⟩,
  ⟨281,282,6,.progression 14,3081815029,10789013⟩,
  ⟨282,283,6,.progression 14,3624945713,13197249⟩,
  ⟨283,284,6,.progression 14,3364643348,12722605⟩,
  ⟨284,286,6,.progression 14,3435577987,13490130⟩,
  ⟨286,287,5,.progression 14,3778691522,15480717⟩,
  ⟨287,288,5,.progression 14,3228150684,13815203⟩,
  ⟨288,290,5,.progression 14,3636247399,16224431⟩,
  ⟨290,291,5,.progression 14,2872713318,13369565⟩,
  ⟨291,320,5,.progression 14,3831869458,18624833⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7797 3577 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3577 7797 55583303126 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨320,322,5,.progression 14,3185209094,16194057⟩,
  ⟨322,323,5,.progression 14,3207142324,17010098⟩,
  ⟨323,325,5,.progression 14,3801141947,21077354⟩,
  ⟨325,326,5,.progression 14,3700643086,21510509⟩,
  ⟨326,327,5,.progression 14,3479466811,21137803⟩,
  ⟨327,328,4,.progression 14,3272090749,20770073⟩,
  ⟨328,330,4,.progression 13,3317254862,22028471⟩,
  ⟨330,331,4,.progression 13,3348406881,23248935⟩,
  ⟨331,332,4,.progression 13,3258697075,23665108⟩,
  ⟨332,334,4,.progression 13,3713874181,28174932⟩,
  ⟨334,335,4,.progression 13,3454085645,27390057⟩,
  ⟨335,336,4,.geometry,3357340675,27152970⟩,
  ⟨336,340,4,.geometry,3262080299,24963370⟩,
  ⟨340,341,4,.geometry,3717990813,26959751⟩,
  ⟨341,345,4,.geometry,3564026014,24456057⟩,
  ⟨345,349,4,.geometry,3206712462,20796436⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 17007 7797 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7797 17007 55212698899 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨349,352,3,.geometry,3472831112,21356411⟩,
  ⟨352,384,3,.geometry,3517614552,20522076⟩,
  ⟨384,389,3,.geometry,3214453446,17725035⟩,
  ⟨389,394,3,.geometry,3539208049,18530203⟩,
  ⟨394,398,3,.geometry,3586064281,17749976⟩,
  ⟨398,402,3,.geometry,3596474275,16856765⟩,
  ⟨402,407,3,.geometry,3536601223,15677351⟩,
  ⟨407,411,3,.geometry,3276724813,13769891⟩,
  ⟨411,418,3,.geometry,3507592342,13932010⟩,
  ⟨418,452,2,.geometry,3339561736,12567965⟩,
  ⟨452,458,2,.geometry,3686317536,13143708⟩,
  ⟨458,463,2,.geometry,3327917394,11244167⟩,
  ⟨463,470,2,.geometry,3400428393,10892929⟩,
  ⟨470,475,2,.geometry,3822001088,11590460⟩,
  ⟨475,482,2,.geometry,3441938430,9886416⟩,
  ⟨482,516,2,.geometry,3503728977,9524082⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 37114 17007 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 17007 37114 56004427092 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨516,522,1,.geometry,3417142438,8805735⟩,
  ⟨522,528,1,.geometry,3445466170,8414820⟩,
  ⟨528,533,1,.geometry,3792188890,8763412⟩,
  ⟨533,540,1,.geometry,3334470024,7295398⟩,
  ⟨540,546,1,.geometry,3415436023,7077006⟩,
  ⟨546,581,1,.geometry,3580059963,7018987⟩,
  ⟨581,589,1,.geometry,3587386972,6653648⟩,
  ⟨589,596,1,.geometry,3514360493,6162869⟩,
  ⟨596,604,1,.geometry,3656078926,6060585⟩,
  ⟨604,611,1,.geometry,3607095801,5656459⟩,
  ⟨611,647,1,.geometry,3474226645,5142847⟩,
  ⟨647,654,0,.geometry,3545879890,4968029⟩,
  ⟨654,662,0,.geometry,3493423020,4640022⟩,
  ⟨662,674,0,.geometry,3714139299,4670929⟩,
  ⟨674,716,0,.geometry,3579332056,4260828⟩,
  ⟨716,728,0,.geometry,3672409025,4136708⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 81003 37114 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 37114 81003 56928823917 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨728,769,0,.geometry,3612508668,3852313⟩,
  ⟨769,782,0,.geometry,3569390083,3599117⟩,
  ⟨782,795,0,.geometry,3731438854,3558575⟩,
  ⟨795,837,0,.geometry,3625865322,3270569⟩,
  ⟨837,852,0,.geometry,3651602197,3112892⟩,
  ⟨852,866,0,.geometry,3669720301,2954461⟩,
  ⟨866,910,0,.geometry,3666823457,2787945⟩,
  ⟨910,924,0,.geometry,3667530727,2632598⟩,
  ⟨924,968,0,.geometry,3803535047,2577241⟩,
  ⟨968,981,0,.geometry,3747749672,2394810⟩,
  ⟨981,1024,16,.geometry,3805173850,2301592⟩,
  ⟨1024,1037,16,.geometry,3685403251,2111874⟩,
  ⟨1037,1051,16,.geometry,3876228465,2101636⟩,
  ⟨1051,1097,16,.geometry,3721634493,1909852⟩,
  ⟨1097,1155,16,.geometry,3705166645,1799276⟩,
  ⟨1155,1182,16,.geometry,3840620739,1762891⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 176807 81003 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 81003 176807 59423119413 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1182,1238,16,.geometry,3815415697,1655950⟩,
  ⟨1238,1291,16,.geometry,3853474770,1581478⟩,
  ⟨1291,1345,16,.geometry,3800143686,1473351⟩,
  ⟨1345,1372,16,.geometry,3931440958,1439559⟩,
  ⟨1372,1377,16,.geometry,3859759300,1333561⟩,
  ⟨1377,1410,16,.geometry,3852584648,1257299⟩,
  ⟨1410,1415,16,.geometry,3965017609,1219906⟩,
  ⟨1415,1420,16,.geometry,3886065112,1128043⟩,
  ⟨1420,1425,16,.geometry,4012677465,1097836⟩,
  ⟨1425,1429,16,.geometry,3943969087,1016930⟩,
  ⟨1429,1433,16,.geometry,3960272330,961597⟩,
  ⟨1433,1439,16,.geometry,4117957191,941210⟩,
  ⟨1439,1443,16,.geometry,4159835162,894702⟩,
  ⟨1443,1472,16,.geometry,1163492712,240312⟩,
  ⟨1472,1476,16,.off,2973055714,0⟩,
  ⟨1476,1480,16,.off,4156950116,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 367559 176807 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 176807 367559 59468353291 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1480,1485,16,.off,4144960561,0⟩,
  ⟨1485,1490,16,.off,4212980704,0⟩,
  ⟨1490,1495,16,.off,4334159981,0⟩,
  ⟨1495,1499,16,.off,4377217044,0⟩,
  ⟨1499,1539,16,.off,4337518345,0⟩,
  ⟨1539,1544,15,.off,4454920215,0⟩,
  ⟨1544,1549,15,.off,4478728949,0⟩,
  ⟨1549,1554,15,.off,4498982980,0⟩,
  ⟨1554,1600,15,.off,4487616107,0⟩,
  ⟨1600,1605,15,.off,4584565534,0⟩,
  ⟨1605,1610,15,.off,4570167277,0⟩,
  ⟨1610,1615,15,.off,4600401173,0⟩,
  ⟨1615,1666,15,.off,4675219871,0⟩,
  ⟨1666,1671,15,.off,4731799312,0⟩,
  ⟨1671,1676,15,.off,4729347107,0⟩,
  ⟨1676,1729,15,.off,4837201772,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 802322 367559 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 367559 802322 72055786932 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1729,1734,15,.off,4856838850,0⟩,
  ⟨1734,1739,15,.off,4926222491,0⟩,
  ⟨1739,1795,15,.off,4967267786,0⟩,
  ⟨1795,1800,15,.off,5019276538,0⟩,
  ⟨1800,1856,15,.off,5092805736,0⟩,
  ⟨1856,1861,15,.off,5125998412,0⟩,
  ⟨1861,3522,15,.off,583710361,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1080924 802322 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 802322 1080924 30572120174 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M81_353 (atoms : Atoms) : Ideal.Paid params 81 353 139256406732 [] :=
  Ideal.Paid.append (o := params) (a := 81) (b := 166) (c := 353)
    (x := 70785569561) (y := 68470837171) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M43_353 (atoms : Atoms) : Ideal.Paid params 43 353 219058193357 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 81) (c := 353)
    (x := 79801786625) (y := 139256406732) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M81_353 atoms)

private theorem M353_1643 (atoms : Atoms) : Ideal.Paid params 353 1643 123455867589 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 759) (c := 1643)
    (x := 64101652491) (y := 59354215098) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1643_7797 (atoms : Atoms) : Ideal.Paid params 1643 7797 111316414038 [] :=
  Ideal.Paid.append (o := params) (a := 1643) (b := 3577) (c := 7797)
    (x := 55733110912) (y := 55583303126) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M353_7797 (atoms : Atoms) : Ideal.Paid params 353 7797 234772281627 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 1643) (c := 7797)
    (x := 123455867589) (y := 111316414038) (xs := []) (ys := [])
    (by decide) (by decide) (M353_1643 atoms) (M1643_7797 atoms)

private theorem M43_7797 (atoms : Atoms) : Ideal.Paid params 43 7797 453830474984 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 353) (c := 7797)
    (x := 219058193357) (y := 234772281627) (xs := []) (ys := [])
    (by decide) (by decide) (M43_353 atoms) (M353_7797 atoms)

private theorem M17007_81003 (atoms : Atoms) : Ideal.Paid params 17007 81003 112933251009 [] :=
  Ideal.Paid.append (o := params) (a := 17007) (b := 37114) (c := 81003)
    (x := 56004427092) (y := 56928823917) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7797_81003 (atoms : Atoms) : Ideal.Paid params 7797 81003 168145949908 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 17007) (c := 81003)
    (x := 55212698899) (y := 112933251009) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M17007_81003 atoms)

private theorem M81003_367559 (atoms : Atoms) : Ideal.Paid params 81003 367559 118891472704 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 176807) (c := 367559)
    (x := 59423119413) (y := 59468353291) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M367559_1080924 (atoms : Atoms) : Ideal.Paid params 367559 1080924 102627907106 [] :=
  Ideal.Paid.append (o := params) (a := 367559) (b := 802322) (c := 1080924)
    (x := 72055786932) (y := 30572120174) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M81003_1080924 (atoms : Atoms) : Ideal.Paid params 81003 1080924 221519379810 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 367559) (c := 1080924)
    (x := 118891472704) (y := 102627907106) (xs := []) (ys := [])
    (by decide) (by decide) (M81003_367559 atoms) (M367559_1080924 atoms)

private theorem M7797_1080924 (atoms : Atoms) : Ideal.Paid params 7797 1080924 389665329718 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 81003) (c := 1080924)
    (x := 168145949908) (y := 221519379810) (xs := []) (ys := [])
    (by decide) (by decide) (M7797_81003 atoms) (M81003_1080924 atoms)

private theorem M43_1080924 (atoms : Atoms) : Ideal.Paid params 43 1080924 843495804702 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 7797) (c := 1080924)
    (x := 453830474984) (y := 389665329718) (xs := []) (ys := [])
    (by decide) (by decide) (M43_7797 atoms) (M7797_1080924 atoms)

private theorem budget : ticks 155968928126 ≤ params.sharpMainLo - ticks 843495804702 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 155968928126 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 843495804702) (amount := 155968928126)
    valid logRange (M43_1080924 atoms) budget

end Ideal.G546
