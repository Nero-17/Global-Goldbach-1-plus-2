import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G531 and Blocks.VerifiedGroups.V531. -/
namespace Ideal.G531

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨18671168000000000,19567384064000000,41,845623⟩
def heads : Array DesignQuote := #[
  ⟨1,4,3654392904902127583,1219366832739228978,7174165413150541486225361⟩,
  ⟨1,5,7079893777181435886,1931464261307413879,6664236989176605939410323⟩,
  ⟨2,5,9112471220698047647,2184298853922634586,6541150817872552531558418⟩,
  ⟨2,6,16605645586665076387,3431869545489985493,6155407548875028012308249⟩,
  ⟨2,7,26780823730622187721,5035288923973853519,5845494153270179253252558⟩,
  ⟨2,8,40086110873638595662,7024288329918390406,5615906473354014698671649⟩,
  ⟨2,9,56974062126689380266,9420634377777021011,5450930469863342929033410⟩,
  ⟨2,10,77150559148004402347,12203720611828257409,5308256698663918127752010⟩,
  ⟨2,11,101213261333364456406,15400790932719727963,5198153758709925084387885⟩,
  ⟨3,11,165016833999257201171,21773374108433869160,5065473444087839405971105⟩,
  ⟨4,11,277027934912176330473,31609267610415521549,5026326710035796214023874⟩,
  ⟨5,11,450753369613433012235,45119497020963168694,5009841360262297525678063⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨21,22,11,.progression 8,12586015302,338377331⟩,
  ⟨22,24,11,.progression 8,11989836571,309396246⟩,
  ⟨24,25,12,.geometry,0,0⟩,
  ⟨25,27,11,.progression 8,10953029872,262284841⟩,
  ⟨27,28,12,.geometry,0,0⟩,
  ⟨28,29,12,.geometry,0,0⟩,
  ⟨29,31,11,.progression 7,9696955716,209920069⟩,
  ⟨31,32,12,.geometry,0,0⟩,
  ⟨32,33,12,.geometry,0,0⟩,
  ⟨33,35,11,.progression 6,8700813950,172604829⟩,
  ⟨35,66,11,.progression 6,8415374943,162433997⟩,
  ⟨66,67,12,.geometry,0,0⟩,
  ⟨67,70,11,.progression 6,7656175250,136912568⟩,
  ⟨70,72,11,.progression 5,7220950256,122950542⟩,
  ⟨72,75,10,.progression 5,7023435068,116903357⟩,
  ⟨75,76,12,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 78 41 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 41 78 86074370708 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨76,79,10,.progression 5,6486407419,101290321⟩,
  ⟨79,80,10,.progression 5,6173015376,92767190⟩,
  ⟨80,81,12,.geometry,0,0⟩,
  ⟨81,82,10,.progression 4,5753470222,81809658⟩,
  ⟨82,83,12,.geometry,0,0⟩,
  ⟨83,84,10,.progression 4,5277774210,70035643⟩,
  ⟨84,85,10,.progression 4,10040356438,128206058⟩,
  ⟨85,86,10,.progression 4,9483020505,116016502⟩,
  ⟨86,87,10,.progression 3,4531737860,53573510⟩,
  ⟨87,88,12,.geometry,0,0⟩,
  ⟨88,89,12,.geometry,0,0⟩,
  ⟨89,90,10,.progression 3,7942384397,84604231⟩,
  ⟨90,91,10,.progression 3,3739787262,38083940⟩,
  ⟨91,92,10,.progression 3,3685457282,37125185⟩,
  ⟨92,93,10,.progression 2,6835180490,64760409⟩,
  ⟨93,94,10,.progression 2,3266267525,29837354⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 159 78 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 78 159 74112968987 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨94,95,10,.progression 2,3147334367,27924084⟩,
  ⟨95,96,10,.progression 1,6038515474,51823119⟩,
  ⟨96,97,10,.progression 1,5705142789,46808038⟩,
  ⟨97,98,12,.geometry,0,0⟩,
  ⟨98,99,10,.progression 1,10545112626,81513645⟩,
  ⟨99,128,12,.geometry,0,0⟩,
  ⟨128,129,10,.progression 1,2438451508,17818502⟩,
  ⟨129,130,10,.progression 0,6829253466,47313738⟩,
  ⟨130,131,9,.progression 0,6508699726,43400570⟩,
  ⟨131,132,9,.progression 0,2055274907,13153465⟩,
  ⟨132,133,9,.progression 0,3970446042,24773889⟩,
  ⟨133,134,9,.progression 0,5689382563,34360267⟩,
  ⟨134,135,9,.progression 0,3664014175,21602967⟩,
  ⟨135,136,9,.progression 0,1763815458,10137144⟩,
  ⟨136,137,9,.progression 15,6634160371,36570907⟩,
  ⟨137,138,9,.progression 15,1564805133,8238788⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 337 159 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 159 337 67019847728 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨138,139,9,.progression 15,4515805678,23078903⟩,
  ⟨139,140,9,.progression 15,4326798044,21417784⟩,
  ⟨140,141,9,.progression 15,4117539124,19665292⟩,
  ⟨141,142,9,.progression 15,3940864361,18255755⟩,
  ⟨142,143,9,.progression 15,3749572415,16802949⟩,
  ⟨143,144,9,.progression 15,4773831820,20774751⟩,
  ⟨144,145,9,.progression 15,5677158245,23976901⟩,
  ⟨145,146,9,.progression 15,3226615450,13218201⟩,
  ⟨146,147,9,.progression 15,3114797935,12526858⟩,
  ⟨147,148,9,.progression 15,2973616313,11690341⟩,
  ⟨148,149,9,.progression 15,2831960376,10893460⟩,
  ⟨149,150,9,.progression 15,4532757089,17151959⟩,
  ⟨150,151,9,.progression 14,5181326305,19003814⟩,
  ⟨151,152,9,.progression 14,4099998404,14551487⟩,
  ⟨152,153,9,.progression 14,3937706103,13639813⟩,
  ⟨153,154,9,.progression 14,3002733229,10122633⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 723 337 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 337 723 64269851792 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨154,155,9,.progression 14,4290967803,14101186⟩,
  ⟨155,156,9,.progression 14,2751471994,8871707⟩,
  ⟨156,157,9,.progression 14,4566840839,14383104⟩,
  ⟨157,158,9,.progression 14,3126052351,9680139⟩,
  ⟨158,159,9,.progression 14,3604298587,11003386⟩,
  ⟨159,160,9,.progression 14,3434844293,10331804⟩,
  ⟨160,161,9,.progression 14,3825971124,11372842⟩,
  ⟨161,162,9,.progression 14,4694964156,13824429⟩,
  ⟨162,163,9,.progression 14,3980455080,11638869⟩,
  ⟨163,192,9,.progression 14,2862301996,8336053⟩,
  ⟨192,193,9,.progression 13,3642044363,10408478⟩,
  ⟨193,194,8,.progression 13,3485574548,9799524⟩,
  ⟨194,195,8,.progression 13,3776713038,10491763⟩,
  ⟨195,196,8,.progression 13,2387735785,6540419⟩,
  ⟨196,197,8,.progression 13,5306129313,14386952⟩,
  ⟨197,198,8,.progression 13,3256147096,8765653⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1565 723 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 723 1565 59166448674 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨198,199,8,.progression 13,4501510537,12065038⟩,
  ⟨199,200,8,.progression 13,3295368804,8813065⟩,
  ⟨200,201,8,.progression 13,3161468351,8459059⟩,
  ⟨201,202,8,.progression 13,3321051036,8912784⟩,
  ⟨202,256,8,.progression 13,3179612794,8577993⟩,
  ⟨256,257,8,.progression 13,4148189899,11277373⟩,
  ⟨257,258,8,.progression 13,2920729301,8013379⟩,
  ⟨258,260,8,.progression 13,3795860460,10554744⟩,
  ⟨260,261,7,.progression 13,4111374624,11612897⟩,
  ⟨261,262,7,.progression 13,3007746449,8646387⟩,
  ⟨262,264,7,.progression 13,3093553966,9077092⟩,
  ⟨264,265,7,.progression 13,4869684957,14591811⟩,
  ⟨265,266,7,.progression 13,3031395175,9313006⟩,
  ⟨266,267,7,.progression 13,3480899302,10970374⟩,
  ⟨267,269,7,.progression 13,2773463511,8987315⟩,
  ⟨269,270,7,.progression 13,3729055799,12408948⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3407 1565 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1565 3407 56583246230 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨270,271,6,.progression 13,3726363239,12817081⟩,
  ⟨271,273,6,.progression 13,3574508946,12676191⟩,
  ⟨273,274,6,.progression 13,3722591969,13678663⟩,
  ⟨274,275,6,.progression 13,3413153891,12990415⟩,
  ⟨275,277,6,.progression 13,3413319576,13452841⟩,
  ⟨277,278,6,.progression 13,3399999952,13917691⟩,
  ⟨278,279,5,.progression 13,3382470132,14394001⟩,
  ⟨279,281,5,.progression 13,3724304748,16527828⟩,
  ⟨281,282,5,.progression 13,3093807651,14273013⟩,
  ⟨282,283,5,.progression 13,3638966328,17513822⟩,
  ⟨283,284,5,.progression 13,3377579649,16930222⟩,
  ⟨284,286,5,.progression 13,3448707404,17995942⟩,
  ⟨286,287,5,.progression 13,3795298005,20702536⟩,
  ⟨287,288,5,.progression 13,3247175423,18516675⟩,
  ⟨288,290,5,.progression 13,3663054086,21787867⟩,
  ⟨290,291,5,.progression 13,2898326691,17985863⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7426 3407 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3407 7426 55775788341 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨291,320,4,.progression 13,3868346437,25097078⟩,
  ⟨320,322,4,.progression 13,3214711949,21855333⟩,
  ⟨322,323,4,.progression 13,3236046205,22986880⟩,
  ⟨323,325,4,.progression 13,3834364033,28518996⟩,
  ⟨325,326,4,.progression 12,3731877737,29084623⟩,
  ⟨326,327,4,.progression 12,3507820239,28539099⟩,
  ⟨327,328,4,.progression 12,3297890253,28006089⟩,
  ⟨328,330,4,.progression 12,3348629469,29682256⟩,
  ⟨330,331,4,.progression 12,3385762045,31374792⟩,
  ⟨331,332,4,.geometry,3300835682,29654873⟩,
  ⟨332,334,3,.geometry,3766723742,32052838⟩,
  ⟨334,335,3,.geometry,3501230957,28250414⟩,
  ⟨335,336,3,.geometry,3401117164,26003192⟩,
  ⟨336,340,3,.geometry,3302523092,23906309⟩,
  ⟨340,341,3,.geometry,3761682932,25818154⟩,
  ⟨341,345,3,.geometry,3603471258,23420478⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 16198 7426 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7426 16198 56497284598 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨345,349,3,.geometry,3239884627,19915822⟩,
  ⟨349,352,3,.geometry,3511593832,20452086⟩,
  ⟨352,384,3,.geometry,3562910587,19653080⟩,
  ⟨384,389,3,.geometry,3261979767,16974479⟩,
  ⟨389,394,2,.geometry,3590851684,17745552⟩,
  ⟨394,398,2,.geometry,3634654970,16998363⟩,
  ⟨398,402,2,.geometry,3641437131,16142975⟩,
  ⟨402,407,2,.geometry,3576894568,15013502⟩,
  ⟨407,411,2,.geometry,3310459846,13186813⟩,
  ⟨411,418,2,.geometry,3539505524,13342067⟩,
  ⟨418,452,1,.geometry,3366674352,12035781⟩,
  ⟨452,458,1,.geometry,3718987053,12587145⟩,
  ⟨458,463,1,.geometry,3359977328,10768039⟩,
  ⟨463,470,1,.geometry,3435886379,10431674⟩,
  ⟨470,475,1,.geometry,3865097237,11099668⟩,
  ⟨475,482,1,.geometry,3483752145,9467782⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 35347 16198 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 16198 35347 56336361858 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨482,516,1,.geometry,3549515189,9120790⟩,
  ⟨516,522,1,.geometry,3466905360,8432862⟩,
  ⟨522,528,1,.geometry,3502120611,8058500⟩,
  ⟨528,533,1,.geometry,3862165053,8392331⟩,
  ⟨533,540,1,.geometry,3402872594,6986479⟩,
  ⟨540,546,0,.geometry,3491967532,6777334⟩,
  ⟨546,581,0,.geometry,3655780371,6721773⟩,
  ⟨581,589,0,.geometry,3658586970,6371904⟩,
  ⟨589,596,0,.geometry,3579334418,5901906⟩,
  ⟨596,604,0,.geometry,3718526629,5803954⟩,
  ⟨604,611,0,.geometry,3663544548,5416940⟩,
  ⟨611,647,0,.geometry,3523278224,4925077⟩,
  ⟨647,654,0,.geometry,3596674313,4757662⟩,
  ⟨654,662,0,.geometry,3549975000,4443544⟩,
  ⟨662,674,0,.geometry,3781605002,4473143⟩,
  ⟨674,716,0,.geometry,3651721849,4080407⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 77146 35347 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 35347 77146 57755238269 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨716,728,0,.geometry,3754560993,3961543⟩,
  ⟨728,769,0,.geometry,3701275539,3689190⟩,
  ⟨769,782,0,.geometry,3665402600,3446716⟩,
  ⟨782,795,0,.geometry,3840741699,3407891⟩,
  ⟨795,837,15,.geometry,3733419858,3132080⟩,
  ⟨837,852,15,.geometry,3752420267,2981080⟩,
  ⟨852,866,15,.geometry,3763178123,2829358⟩,
  ⟨866,910,15,.geometry,3752118952,2669893⟩,
  ⟨910,924,15,.geometry,3744480610,2521123⟩,
  ⟨924,968,15,.geometry,3874410221,2468111⟩,
  ⟨968,981,15,.geometry,3808404868,2293405⟩,
  ⟨981,1024,15,.geometry,3872933835,2204134⟩,
  ⟨1024,1037,15,.geometry,3758459274,2022450⟩,
  ⟨1037,1051,15,.geometry,3961354699,2012646⟩,
  ⟨1051,1097,15,.geometry,3811549493,1828983⟩,
  ⟨1097,1155,15,.geometry,3803142158,1723089⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 168388 77146 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 77146 168388 60641044881 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1155,1182,15,.geometry,3951424617,1688245⟩,
  ⟨1182,1238,15,.geometry,3934921307,1585832⟩,
  ⟨1238,1291,15,.geometry,3983985672,1514514⟩,
  ⟨1291,1345,15,.geometry,3938990955,1410966⟩,
  ⟨1345,1372,15,.geometry,4085946508,1378605⟩,
  ⟨1372,1377,15,.geometry,4022596035,1277096⟩,
  ⟨1377,1410,15,.geometry,4026348243,1204063⟩,
  ⟨1410,1415,15,.geometry,4156122550,1168254⟩,
  ⟨1415,1420,15,.geometry,4085539202,1080280⟩,
  ⟨1420,1422,15,.geometry,2729320096,685117⟩,
  ⟨1422,1425,15,.off,1501567555,0⟩,
  ⟨1425,1429,15,.off,4172511010,0⟩,
  ⟨1429,1433,15,.off,4203505559,0⟩,
  ⟨1433,1439,15,.off,4385575534,0⟩,
  ⟨1439,1443,15,.off,4445408941,0⟩,
  ⟨1443,1476,14,.off,4429447406,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 350057 168388 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 168388 350057 62066204162 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1476,1480,14,.off,4434289219,0⟩,
  ⟨1480,1485,14,.off,4404841036,0⟩,
  ⟨1485,1490,14,.off,4460088852,0⟩,
  ⟨1490,1495,14,.off,4570079444,0⟩,
  ⟨1495,1499,14,.off,4596779086,0⟩,
  ⟨1499,1539,14,.off,4536092770,0⟩,
  ⟨1539,1544,14,.off,4661523894,0⟩,
  ⟨1544,1549,14,.off,4700368122,0⟩,
  ⟨1549,1554,14,.off,4736019341,0⟩,
  ⟨1554,1600,14,.off,4738987225,0⟩,
  ⟨1600,1605,14,.off,4856951937,0⟩,
  ⟨1605,1610,14,.off,4857697820,0⟩,
  ⟨1610,1615,14,.off,4906572097,0⟩,
  ⟨1615,1666,14,.off,5003731367,0⟩,
  ⟨1666,1671,14,.off,5082354449,0⟩,
  ⟨1671,1676,14,.off,5098290651,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 764117 350057 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 350057 764117 75644667310 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1676,1729,14,.off,5233940564,0⟩,
  ⟨1729,1734,14,.off,5275157034,0⟩,
  ⟨1734,3521,14,.off,403657135,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 845623 764117 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 764117 845623 10912754733 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M78_337 (atoms : Atoms) : Ideal.Paid params 78 337 141132816715 [] :=
  Ideal.Paid.append (o := params) (a := 78) (b := 159) (c := 337)
    (x := 74112968987) (y := 67019847728) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M41_337 (atoms : Atoms) : Ideal.Paid params 41 337 227207187423 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 78) (c := 337)
    (x := 86074370708) (y := 141132816715) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M78_337 atoms)

private theorem M337_1565 (atoms : Atoms) : Ideal.Paid params 337 1565 123436300466 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 723) (c := 1565)
    (x := 64269851792) (y := 59166448674) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1565_7426 (atoms : Atoms) : Ideal.Paid params 1565 7426 112359034571 [] :=
  Ideal.Paid.append (o := params) (a := 1565) (b := 3407) (c := 7426)
    (x := 56583246230) (y := 55775788341) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M337_7426 (atoms : Atoms) : Ideal.Paid params 337 7426 235795335037 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 1565) (c := 7426)
    (x := 123436300466) (y := 112359034571) (xs := []) (ys := [])
    (by decide) (by decide) (M337_1565 atoms) (M1565_7426 atoms)

private theorem M41_7426 (atoms : Atoms) : Ideal.Paid params 41 7426 463002522460 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 337) (c := 7426)
    (x := 227207187423) (y := 235795335037) (xs := []) (ys := [])
    (by decide) (by decide) (M41_337 atoms) (M337_7426 atoms)

private theorem M16198_77146 (atoms : Atoms) : Ideal.Paid params 16198 77146 114091600127 [] :=
  Ideal.Paid.append (o := params) (a := 16198) (b := 35347) (c := 77146)
    (x := 56336361858) (y := 57755238269) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7426_77146 (atoms : Atoms) : Ideal.Paid params 7426 77146 170588884725 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 16198) (c := 77146)
    (x := 56497284598) (y := 114091600127) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M16198_77146 atoms)

private theorem M77146_350057 (atoms : Atoms) : Ideal.Paid params 77146 350057 122707249043 [] :=
  Ideal.Paid.append (o := params) (a := 77146) (b := 168388) (c := 350057)
    (x := 60641044881) (y := 62066204162) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M350057_845623 (atoms : Atoms) : Ideal.Paid params 350057 845623 86557422043 [] :=
  Ideal.Paid.append (o := params) (a := 350057) (b := 764117) (c := 845623)
    (x := 75644667310) (y := 10912754733) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M77146_845623 (atoms : Atoms) : Ideal.Paid params 77146 845623 209264671086 [] :=
  Ideal.Paid.append (o := params) (a := 77146) (b := 350057) (c := 845623)
    (x := 122707249043) (y := 86557422043) (xs := []) (ys := [])
    (by decide) (by decide) (M77146_350057 atoms) (M350057_845623 atoms)

private theorem M7426_845623 (atoms : Atoms) : Ideal.Paid params 7426 845623 379853555811 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 77146) (c := 845623)
    (x := 170588884725) (y := 209264671086) (xs := []) (ys := [])
    (by decide) (by decide) (M7426_77146 atoms) (M77146_845623 atoms)

private theorem M41_845623 (atoms : Atoms) : Ideal.Paid params 41 845623 842856078271 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 7426) (c := 845623)
    (x := 463002522460) (y := 379853555811) (xs := []) (ys := [])
    (by decide) (by decide) (M41_7426 atoms) (M7426_845623 atoms)

private theorem budget : ticks 156810252307 ≤ params.sharpMainLo - ticks 842856078271 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 156810252307 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 842856078271) (amount := 156810252307)
    valid logRange (M41_845623 atoms) budget

end Ideal.G531
