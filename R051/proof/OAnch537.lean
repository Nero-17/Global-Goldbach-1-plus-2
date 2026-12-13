import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G537 and Blocks.VerifiedGroups.V537. -/
namespace Ideal.G537

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨24736553074498938,25923907622074887,41,845623⟩
def heads : Array DesignQuote := #[
  ⟨1,4,3174909582009621348,1059376974642441506,7174165398081733218166201⟩,
  ⟨1,5,6150959475054427480,1678042005765652096,6664236975178864925698506⟩,
  ⟨2,5,7916847821839988767,1897702848276814508,6541150804133344993033889⟩,
  ⟨2,6,14426862485938241952,2981583128927225870,6155407535946045918343887⟩,
  ⟨2,7,23266982227446273570,4374622142827129267,5845494140992147516456193⟩,
  ⟨2,8,34826517541654101760,6102650260913359460,5615906461558215044651576⟩,
  ⟨2,9,49498644954729166679,8184578158422241350,5450930458414063270339157⟩,
  ⟨2,10,67027836577281753037,10602503097527706952,5308256687514314261191596⟩,
  ⟨2,11,87933334472091964072,13380094379600458758,5198153747791584367806577⟩,
  ⟨3,11,143365408771089527211,18916547975094568596,5065473433448183958943397⟩,
  ⟨4,11,240679829280860156986,27461900219608957796,5026326699478365610692918⟩,
  ⟨5,11,391611209663859467628,39199488593666467654,5009841349739493190444214⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨21,22,11,.progression 8,12577957583,335567297⟩,
  ⟨22,24,11,.progression 8,11981748550,306566189⟩,
  ⟨24,25,12,.geometry,0,0⟩,
  ⟨25,27,11,.progression 8,10944885757,259417672⟩,
  ⟨27,28,12,.geometry,0,0⟩,
  ⟨28,29,12,.geometry,0,0⟩,
  ⟨29,31,11,.progression 7,9688736158,207648504⟩,
  ⟨31,32,12,.geometry,0,0⟩,
  ⟨32,33,12,.geometry,0,0⟩,
  ⟨33,35,11,.progression 7,8692527344,170396445⟩,
  ⟨35,66,11,.progression 7,8407066964,160501724⟩,
  ⟨66,67,12,.geometry,0,0⟩,
  ⟨67,70,11,.progression 6,7647808988,135133336⟩,
  ⟨70,72,11,.progression 6,7212548506,121554505⟩,
  ⟨72,75,11,.progression 5,7015204588,115591964⟩,
  ⟨75,76,12,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 78 41 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 41 78 85980862074 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨76,79,11,.progression 5,6480001721,99964049⟩,
  ⟨79,80,10,.progression 5,6167569947,91431609⟩,
  ⟨80,81,12,.geometry,0,0⟩,
  ⟨81,82,10,.progression 5,5747994229,80635770⟩,
  ⟨82,83,12,.geometry,0,0⟩,
  ⟨83,84,10,.progression 4,5272261231,69082833⟩,
  ⟨84,85,10,.progression 4,10029287352,126286927⟩,
  ⟨85,86,10,.progression 4,9471902791,114082078⟩,
  ⟨86,87,10,.progression 4,4526159617,52676015⟩,
  ⟨87,88,12,.geometry,0,0⟩,
  ⟨88,89,12,.geometry,0,0⟩,
  ⟨89,90,10,.progression 3,7931114445,83296492⟩,
  ⟨90,91,10,.progression 3,3734126796,37424589⟩,
  ⟨91,92,10,.progression 3,3679790225,36464466⟩,
  ⟨92,93,10,.progression 2,6823782299,63948778⟩,
  ⟨93,94,10,.progression 2,3260549020,29428889⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 159 78 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 78 159 74009262168 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨94,95,10,.progression 2,3141599858,27513441⟩,
  ⟨95,96,10,.progression 2,6027010585,51063424⟩,
  ⟨96,97,10,.progression 1,5693589549,46097295⟩,
  ⟨97,98,12,.geometry,0,0⟩,
  ⟨98,99,10,.progression 1,10521869915,80075735⟩,
  ⟨99,128,12,.geometry,0,0⟩,
  ⟨128,129,10,.progression 1,2432607221,17454970⟩,
  ⟨129,130,10,.progression 1,6811632339,46547901⟩,
  ⟨130,131,10,.progression 0,6491053508,42732647⟩,
  ⟨131,132,10,.progression 0,2050308637,12929060⟩,
  ⟨132,133,10,.progression 0,3961638378,24322804⟩,
  ⟨133,134,9,.progression 0,5678098981,33679153⟩,
  ⟨134,135,9,.progression 0,3656471377,21146630⟩,
  ⟨135,136,9,.progression 0,1760032882,9907736⟩,
  ⟨136,137,9,.progression 0,6618957650,35747528⟩,
  ⟨137,138,9,.progression 15,1560987359,8109605⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 337 159 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 159 337 66863186168 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨138,139,9,.progression 15,4504317965,22689099⟩,
  ⟨139,140,9,.progression 15,4315272429,21025491⟩,
  ⟨140,141,9,.progression 15,4105969623,19270113⟩,
  ⟨141,142,9,.progression 15,3929255940,17858019⟩,
  ⟨142,143,9,.progression 15,3737919870,16402311⟩,
  ⟨143,144,9,.progression 15,4758240397,20236970⟩,
  ⟨144,145,9,.progression 15,5657595164,23299819⟩,
  ⟨145,146,9,.progression 15,3214829484,12808783⟩,
  ⟨146,147,9,.progression 15,3102980377,12115365⟩,
  ⟨147,148,9,.progression 15,2961757373,11276124⟩,
  ⟨148,149,9,.progression 15,2820057808,10476370⟩,
  ⟨149,150,9,.progression 15,4512859072,16452836⟩,
  ⟨150,151,9,.progression 15,5157361640,18420899⟩,
  ⟨151,152,9,.progression 14,4079950452,14153663⟩,
  ⟨152,153,9,.progression 14,3917597552,13239596⟩,
  ⟨153,154,9,.progression 14,2986588795,9800182⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 723 337 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 337 723 64022079581 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨154,155,9,.progression 14,4266663613,13614048⟩,
  ⟨155,156,9,.progression 14,2735222232,8545092⟩,
  ⟨156,157,9,.progression 14,4538291833,13807100⟩,
  ⟨157,158,9,.progression 14,3105595640,9266155⟩,
  ⟨158,159,9,.progression 14,3579677655,10503722⟩,
  ⟨159,160,9,.progression 14,3410135381,9828659⟩,
  ⟨160,161,9,.progression 14,3797045007,10781920⟩,
  ⟨161,162,9,.progression 14,4657644869,13059584⟩,
  ⟨162,163,9,.progression 14,3947166028,10954401⟩,
  ⟨163,192,9,.progression 14,2837257313,7819620⟩,
  ⟨192,193,9,.progression 14,3608535672,9893747⟩,
  ⟨193,194,9,.progression 13,3454690736,9358916⟩,
  ⟨194,195,9,.progression 13,3745798571,9993380⟩,
  ⟨195,196,9,.progression 13,2370578456,6205610⟩,
  ⟨196,197,8,.progression 13,5266948213,13600239⟩,
  ⟨197,198,8,.progression 13,3230868842,8256534⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1565 723 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 723 1565 58717608788 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨198,199,8,.progression 13,4464873848,11325028⟩,
  ⟨199,200,8,.progression 13,3267079016,8239804⟩,
  ⟨200,201,8,.progression 13,3133087944,7882415⟩,
  ⟨201,202,8,.progression 13,3289721567,8274330⟩,
  ⟨202,256,8,.progression 13,3148177980,7935605⟩,
  ⟨256,257,8,.progression 13,4105177687,10395917⟩,
  ⟨257,258,8,.progression 13,2889087754,7363271⟩,
  ⟨258,260,8,.progression 13,3752552244,9662232⟩,
  ⟨260,261,8,.progression 13,4066019490,10595075⟩,
  ⟨261,262,8,.progression 13,2975978610,7863326⟩,
  ⟨262,264,7,.progression 13,3061753889,8228492⟩,
  ⟨264,265,7,.progression 13,4817269460,13189549⟩,
  ⟨265,266,7,.progression 13,2997088009,8392681⟩,
  ⟨266,267,7,.progression 13,3439590198,9859359⟩,
  ⟨267,269,7,.progression 13,2738919410,8055817⟩,
  ⟨269,270,7,.progression 13,3680542108,11097687⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3407 1565 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1565 3407 55975279802 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨270,271,7,.progression 13,3679863172,11434785⟩,
  ⟨271,273,7,.progression 13,3532126925,11286316⟩,
  ⟨273,274,6,.progression 13,3680164560,12153170⟩,
  ⟨274,275,6,.progression 13,3372355113,11519981⟩,
  ⟨275,277,6,.progression 13,3370606653,11909904⟩,
  ⟨277,278,6,.progression 13,3355352742,12301019⟩,
  ⟨278,279,6,.progression 13,3340659965,12703172⟩,
  ⟨279,281,6,.progression 13,3681517108,14565276⟩,
  ⟨281,282,5,.progression 13,3059653026,12562996⟩,
  ⟨282,283,5,.progression 13,3596782371,15397097⟩,
  ⟨283,284,5,.progression 13,3336578422,14868538⟩,
  ⟨284,286,5,.progression 13,3404919729,15789674⟩,
  ⟨286,287,5,.progression 13,3744698121,18147419⟩,
  ⟨287,288,5,.progression 13,3201743898,16217571⟩,
  ⟨288,290,5,.progression 13,3609429747,19068656⟩,
  ⟨290,291,5,.progression 13,2853941706,15730636⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7426 3407 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3407 7426 55046049468 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨291,320,5,.progression 13,3810262477,21936519⟩,
  ⟨320,322,5,.progression 13,3170312209,19091897⟩,
  ⟨322,323,5,.progression 13,3195150306,20070420⟩,
  ⟨323,325,4,.progression 13,3784893587,24888895⟩,
  ⟨325,326,4,.progression 13,3681274719,25419423⟩,
  ⟨326,327,4,.progression 12,3458005822,24977613⟩,
  ⟨327,328,4,.progression 12,3248872046,24494594⟩,
  ⟨328,330,4,.progression 12,3296557147,25944681⟩,
  ⟨330,331,4,.progression 12,3330610484,27408264⟩,
  ⟨331,332,4,.progression 12,3244526700,27923150⟩,
  ⟨332,334,4,.geometry,3701349053,32293198⟩,
  ⟨334,335,4,.geometry,3445983446,28462259⟩,
  ⟨335,336,4,.geometry,3353087473,26198186⟩,
  ⟨336,340,3,.geometry,3257752650,24085579⟩,
  ⟨340,341,3,.geometry,3708300738,26011761⟩,
  ⟨341,345,3,.geometry,3549909021,23596105⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 16198 7426 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7426 16198 55639650422 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨345,349,3,.geometry,3189416352,20065168⟩,
  ⟨349,352,3,.geometry,3454384013,20605453⟩,
  ⟨352,384,3,.geometry,3502214473,19800455⟩,
  ⟨384,389,3,.geometry,3203720283,17101767⟩,
  ⟨389,394,3,.geometry,3530895834,17878623⟩,
  ⟨394,398,3,.geometry,3581633246,17125831⟩,
  ⟨398,402,2,.geometry,3595916165,16264028⟩,
  ⟨402,407,2,.geometry,3529991138,15126086⟩,
  ⟨407,411,2,.geometry,3265037739,13285698⟩,
  ⟨411,418,2,.geometry,3488587650,13442117⟩,
  ⟨418,452,2,.geometry,3316635917,12126036⟩,
  ⟨452,458,2,.geometry,3664318596,12681534⟩,
  ⟨458,463,2,.geometry,3311151058,10848787⟩,
  ⟨463,470,1,.geometry,3385093636,10509899⟩,
  ⟨470,475,1,.geometry,3805213724,11182903⟩,
  ⟨475,482,1,.geometry,3427237571,9538779⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 35347 16198 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 16198 35347 55489030559 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨482,516,1,.geometry,3489213569,9189185⟩,
  ⟨516,522,1,.geometry,3405318605,8496098⟩,
  ⟨522,528,1,.geometry,3437071836,8118929⟩,
  ⟨528,533,1,.geometry,3787098785,8455263⟩,
  ⟨533,540,1,.geometry,3333736048,7038869⟩,
  ⟨540,546,1,.geometry,3418628325,6828156⟩,
  ⟨546,581,1,.geometry,3587755775,6772178⟩,
  ⟨581,589,1,.geometry,3599620529,6419685⟩,
  ⟨589,596,0,.geometry,3526686528,5946163⟩,
  ⟨596,604,0,.geometry,3661234878,5847476⟩,
  ⟨604,611,0,.geometry,3604489801,5457560⟩,
  ⟨611,647,0,.geometry,3463789941,4962008⟩,
  ⟨647,654,0,.geometry,3533151490,4793338⟩,
  ⟨654,662,0,.geometry,3484426730,4476864⟩,
  ⟨662,674,0,.geometry,3708571270,4506685⟩,
  ⟨674,716,0,.geometry,3577980231,4111005⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 77146 35347 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 35347 77146 56720193803 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨716,728,0,.geometry,3675312161,3991249⟩,
  ⟨728,769,0,.geometry,3619695468,3716854⟩,
  ⟨769,782,0,.geometry,3581012829,3472562⟩,
  ⟨782,795,0,.geometry,3748451951,3433445⟩,
  ⟨795,837,0,.geometry,3647271414,3155567⟩,
  ⟨837,852,0,.geometry,3678295003,3003434⟩,
  ⟨852,866,0,.geometry,3701930210,2850574⟩,
  ⟨866,910,15,.geometry,3692165469,2689913⟩,
  ⟨910,924,15,.geometry,3681844687,2540028⟩,
  ⟨924,968,15,.geometry,3806597558,2486618⟩,
  ⟨968,981,15,.geometry,3738649835,2310602⟩,
  ⟨981,1024,15,.geometry,3798729268,2220662⟩,
  ⟨1024,1037,15,.geometry,3683206130,2037615⟩,
  ⟨1037,1051,15,.geometry,3878429676,2027737⟩,
  ⟨1051,1097,15,.geometry,3728203577,1842697⟩,
  ⟨1097,1155,15,.geometry,3716311808,1736009⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 168388 77146 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 77146 168388 59419622610 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1155,1182,15,.geometry,3857207620,1700904⟩,
  ⟨1182,1238,15,.geometry,3837027273,1597723⟩,
  ⟨1238,1291,15,.geometry,3880644707,1525870⟩,
  ⟨1291,1345,15,.geometry,3832459719,1421545⟩,
  ⟨1345,1372,15,.geometry,3970786791,1388941⟩,
  ⟨1372,1377,15,.geometry,3904457398,1286671⟩,
  ⟨1377,1410,15,.geometry,3903313564,1213090⟩,
  ⟨1410,1415,15,.geometry,4023907509,1177012⟩,
  ⟨1415,1420,15,.geometry,3950410752,1088379⟩,
  ⟨1420,1425,15,.geometry,4086257559,1059235⟩,
  ⟨1425,1429,15,.geometry,4023481192,981174⟩,
  ⟨1429,1431,15,.geometry,2271611588,527501⟩,
  ⟨1431,1433,15,.off,1775102252,0⟩,
  ⟨1433,1439,15,.off,4216762858,0⟩,
  ⟨1439,1443,15,.off,4267939690,0⟩,
  ⟨1443,1476,15,.off,4253364888,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 350057 168388 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 168388 350057 60069703405 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1476,1480,15,.off,4282321451,0⟩,
  ⟨1480,1485,15,.off,4278971395,0⟩,
  ⟨1485,1490,14,.off,4342386135,0⟩,
  ⟨1490,1495,14,.off,4444317108,0⟩,
  ⟨1495,1499,14,.off,4464985970,0⟩,
  ⟨1499,1539,14,.off,4400634060,0⟩,
  ⟨1539,1544,14,.off,4516668968,0⟩,
  ⟨1544,1549,14,.off,4548392593,0⟩,
  ⟨1549,1554,14,.off,4576798923,0⟩,
  ⟨1554,1600,14,.off,4573366034,0⟩,
  ⟨1600,1605,14,.off,4680653052,0⟩,
  ⟨1605,1610,14,.off,4674663971,0⟩,
  ⟨1610,1615,14,.off,4714702256,0⟩,
  ⟨1615,1666,14,.off,4800832138,0⟩,
  ⟨1666,1671,14,.off,4868768822,0⟩,
  ⟨1671,1676,14,.off,4876356076,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 764117 350057 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 350057 764117 73044818952 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1676,1729,14,.off,4998115472,0⟩,
  ⟨1729,1734,14,.off,5029277763,0⟩,
  ⟨1734,3521,14,.off,384497648,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 845623 764117 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 764117 845623 10411890883 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M78_337 (atoms : Atoms) : Ideal.Paid params 78 337 140872448336 [] :=
  Ideal.Paid.append (o := params) (a := 78) (b := 159) (c := 337)
    (x := 74009262168) (y := 66863186168) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M41_337 (atoms : Atoms) : Ideal.Paid params 41 337 226853310410 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 78) (c := 337)
    (x := 85980862074) (y := 140872448336) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M78_337 atoms)

private theorem M337_1565 (atoms : Atoms) : Ideal.Paid params 337 1565 122739688369 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 723) (c := 1565)
    (x := 64022079581) (y := 58717608788) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1565_7426 (atoms : Atoms) : Ideal.Paid params 1565 7426 111021329270 [] :=
  Ideal.Paid.append (o := params) (a := 1565) (b := 3407) (c := 7426)
    (x := 55975279802) (y := 55046049468) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M337_7426 (atoms : Atoms) : Ideal.Paid params 337 7426 233761017639 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 1565) (c := 7426)
    (x := 122739688369) (y := 111021329270) (xs := []) (ys := [])
    (by decide) (by decide) (M337_1565 atoms) (M1565_7426 atoms)

private theorem M41_7426 (atoms : Atoms) : Ideal.Paid params 41 7426 460614328049 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 337) (c := 7426)
    (x := 226853310410) (y := 233761017639) (xs := []) (ys := [])
    (by decide) (by decide) (M41_337 atoms) (M337_7426 atoms)

private theorem M16198_77146 (atoms : Atoms) : Ideal.Paid params 16198 77146 112209224362 [] :=
  Ideal.Paid.append (o := params) (a := 16198) (b := 35347) (c := 77146)
    (x := 55489030559) (y := 56720193803) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7426_77146 (atoms : Atoms) : Ideal.Paid params 7426 77146 167848874784 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 16198) (c := 77146)
    (x := 55639650422) (y := 112209224362) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M16198_77146 atoms)

private theorem M77146_350057 (atoms : Atoms) : Ideal.Paid params 77146 350057 119489326015 [] :=
  Ideal.Paid.append (o := params) (a := 77146) (b := 168388) (c := 350057)
    (x := 59419622610) (y := 60069703405) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M350057_845623 (atoms : Atoms) : Ideal.Paid params 350057 845623 83456709835 [] :=
  Ideal.Paid.append (o := params) (a := 350057) (b := 764117) (c := 845623)
    (x := 73044818952) (y := 10411890883) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M77146_845623 (atoms : Atoms) : Ideal.Paid params 77146 845623 202946035850 [] :=
  Ideal.Paid.append (o := params) (a := 77146) (b := 350057) (c := 845623)
    (x := 119489326015) (y := 83456709835) (xs := []) (ys := [])
    (by decide) (by decide) (M77146_350057 atoms) (M350057_845623 atoms)

private theorem M7426_845623 (atoms : Atoms) : Ideal.Paid params 7426 845623 370794910634 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 77146) (c := 845623)
    (x := 167848874784) (y := 202946035850) (xs := []) (ys := [])
    (by decide) (by decide) (M7426_77146 atoms) (M77146_845623 atoms)

private theorem M41_845623 (atoms : Atoms) : Ideal.Paid params 41 845623 831409238683 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 7426) (c := 845623)
    (x := 460614328049) (y := 370794910634) (xs := []) (ys := [])
    (by decide) (by decide) (M41_7426 atoms) (M7426_845623 atoms)

private theorem budget : ticks 168300857866 ≤ params.sharpMainLo - ticks 831409238683 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 168300857866 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 831409238683) (amount := 168300857866)
    valid logRange (M41_845623 atoms) budget

end Ideal.G537
