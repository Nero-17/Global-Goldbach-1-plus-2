import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G586 and Blocks.VerifiedGroups.V586. -/
namespace Ideal.G586

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨216320000000000000,224972800000000000,47,2212243⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1128010916089671818,376385254617259573,7537584589014598912133406⟩,
  ⟨1,5,2185369174162188298,596190291762509586,7001824900089541636516080⟩,
  ⟨2,5,2812770244815746726,674233428546665770,6872503595866251949298105⟩,
  ⟨2,6,5125707933188490659,1059324444466588334,6467219865666478018820344⟩,
  ⟨2,7,8266506652407966657,1554256235971173756,6141607296104266484932228⟩,
  ⟨2,8,12373484174924977228,2168206056271159619,5900389473778682311858440⟩,
  ⟨2,9,17586331830995583701,2907892665056608852,5727056338862517481785090⟩,
  ⟨2,10,23814263262745124613,3766955411967638988,5577155192580317455195831⟩,
  ⟨2,11,31241759525388471614,4753803745421827142,5461474806694433363077495⟩,
  ⟨2,12,39840418863477169911,5866114979743449167,5364290386409099627700526⟩,
  ⟨2,13,49568958993124573965,7101877400851253730,5277672018814272977604919⟩,
  ⟨3,13,82934855565148465361,10352401461237986898,5101274598418724298215171⟩,
  ⟨4,13,144969063449351654666,15684811663114538526,5045704624985729182826603⟩,
  ⟨5,13,249030202006616407783,23632121061145594586,5020090151006493644270660⟩,
  ⟨6,13,420373252025485934054,35276581478880379961,5009088213117418742102098⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨26,27,14,.progression 11,10944646272,252130139⟩,
  ⟨27,28,15,.geometry,0,0⟩,
  ⟨28,29,15,.geometry,0,0⟩,
  ⟨29,31,13,.progression 11,9688125172,201532276⟩,
  ⟨31,32,15,.geometry,0,0⟩,
  ⟨32,33,15,.geometry,0,0⟩,
  ⟨33,35,13,.progression 10,8689701155,164926513⟩,
  ⟨35,66,13,.progression 10,8403600307,155064970⟩,
  ⟨66,67,15,.geometry,0,0⟩,
  ⟨67,70,13,.progression 9,7642635036,130271752⟩,
  ⟨70,72,13,.progression 9,7206390323,116882920⟩,
  ⟨72,75,13,.progression 9,7008596058,111101826⟩,
  ⟨75,76,15,.geometry,0,0⟩,
  ⟨76,79,13,.progression 8,6472169292,95926876⟩,
  ⟨79,80,13,.progression 8,6159125189,87617141⟩,
  ⟨80,81,15,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 89 47 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 47 89 73530443217 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨81,82,13,.progression 7,5740042098,76954438⟩,
  ⟨82,83,15,.geometry,0,0⟩,
  ⟨83,84,13,.progression 7,5264865528,65702736⟩,
  ⟨84,85,13,.progression 7,10015095765,120063709⟩,
  ⟨85,86,13,.progression 6,9458358288,108159645⟩,
  ⟨86,87,13,.progression 6,4519629928,49790562⟩,
  ⟨87,88,15,.geometry,0,0⟩,
  ⟨88,89,15,.geometry,0,0⟩,
  ⟨89,90,13,.progression 5,7919342384,78218491⟩,
  ⟨90,91,13,.progression 5,3728504590,35052176⟩,
  ⟨91,92,13,.progression 5,3674229407,34129735⟩,
  ⟨92,93,13,.progression 5,6813266822,59642591⟩,
  ⟨93,94,13,.progression 4,3255461299,27485289⟩,
  ⟨94,95,13,.progression 4,3136645080,25685109⟩,
  ⟨95,96,13,.progression 4,6017386070,47644972⟩,
  ⟨96,97,12,.progression 4,5683938919,43017971⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 182 89 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 89 182 75998313602 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨97,98,15,.geometry,0,0⟩,
  ⟨98,99,12,.progression 4,10498842310,74867991⟩,
  ⟨99,128,15,.geometry,0,0⟩,
  ⟨128,129,12,.progression 3,2425991213,16246829⟩,
  ⟨129,130,12,.progression 3,6789657017,43071375⟩,
  ⟨130,131,12,.progression 3,6467664913,39542632⟩,
  ⟨131,132,12,.progression 2,2042009324,11986896⟩,
  ⟨132,133,12,.progression 2,3944418462,22498193⟩,
  ⟨133,134,12,.progression 2,5651295481,31050629⟩,
  ⟨134,135,12,.progression 2,3639082977,19444389⟩,
  ⟨135,136,12,.progression 1,1751592500,9081921⟩,
  ⟨136,137,12,.progression 1,6586759765,32515485⟩,
  ⟨137,138,12,.progression 1,1553284875,7328500⟩,
  ⟨138,139,12,.progression 1,4481869683,20535554⟩,
  ⟨139,140,12,.progression 1,4293520030,19064572⟩,
  ⟨140,141,12,.progression 1,4084985550,17512563⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 388 182 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 182 388 64575721629 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨141,142,12,.progression 0,3908918497,16190031⟩,
  ⟨142,143,12,.progression 0,3718280372,14796586⟩,
  ⟨143,144,12,.progression 0,4732874584,18165046⟩,
  ⟨144,145,12,.progression 0,5626938887,20793266⟩,
  ⟨145,146,12,.progression 0,3197083944,11353003⟩,
  ⟨146,147,12,.progression 0,3085636424,10687634⟩,
  ⟨147,148,12,.progression 0,2944918822,9881847⟩,
  ⟨148,149,12,.progression 18,2803724036,9086624⟩,
  ⟨149,150,12,.progression 18,4486300071,14067243⟩,
  ⟨150,151,11,.progression 18,5123535314,15464793⟩,
  ⟨151,152,11,.progression 18,4049986501,11753805⟩,
  ⟨152,153,11,.progression 18,3886301643,10949004⟩,
  ⟨153,154,11,.progression 18,2960334311,8061939⟩,
  ⟨154,155,11,.progression 18,4225508399,11135372⟩,
  ⟨155,156,11,.progression 18,2706870490,6955236⟩,
  ⟨156,157,11,.progression 18,4486580285,11159263⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 835 388 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 388 835 62144293272 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨157,158,11,.progression 18,3067500748,7444233⟩,
  ⟨158,159,11,.progression 18,3532702689,8388630⟩,
  ⟨159,160,11,.progression 18,3361694281,7791046⟩,
  ⟨160,161,11,.progression 18,3738946409,8482582⟩,
  ⟨161,162,11,.progression 18,4580970176,10193664⟩,
  ⟨162,163,11,.progression 17,3877292698,8357754⟩,
  ⟨163,192,11,.progression 17,2783745009,5837872⟩,
  ⟨192,193,11,.progression 17,3535600298,7203341⟩,
  ⟨193,194,11,.progression 17,3380341612,6716481⟩,
  ⟨194,195,11,.progression 17,3660849568,7129589⟩,
  ⟨195,196,11,.progression 17,2312756555,4388917⟩,
  ⟨196,197,11,.progression 17,5135774635,9538474⟩,
  ⟨197,198,11,.progression 17,3149307932,5742836⟩,
  ⟨198,199,11,.progression 17,4350657165,7813769⟩,
  ⟨199,200,11,.progression 17,3182192525,5632058⟩,
  ⟨200,201,11,.progression 17,3050574080,5344724⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1811 835 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 835 1811 56816912350 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨201,202,11,.progression 17,3201723660,5559893⟩,
  ⟨202,256,11,.progression 17,3062673208,5286337⟩,
  ⟨256,257,11,.progression 16,3991878692,6863968⟩,
  ⟨257,258,11,.progression 16,2808127460,4742918⟩,
  ⟨258,260,11,.progression 16,3645418221,6042212⟩,
  ⟨260,261,11,.progression 16,3947851498,6445331⟩,
  ⟨261,262,11,.progression 16,2887925792,4656134⟩,
  ⟨262,264,11,.progression 16,2970095349,4738030⟩,
  ⟨264,265,11,.progression 16,4675001006,7401121⟩,
  ⟨265,266,11,.progression 16,2909955477,4580287⟩,
  ⟨266,267,10,.progression 16,3339446222,5243250⟩,
  ⟨267,269,10,.progression 16,2655942733,4174918⟩,
  ⟨269,270,10,.progression 16,3564935347,5622299⟩,
  ⟨270,271,10,.progression 16,3559373610,5649400⟩,
  ⟨271,273,10,.progression 16,3412143336,5458513⟩,
  ⟨273,274,10,.progression 16,3550839977,5744837⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3942 1811 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1811 3942 54271541036 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨274,275,10,.progression 16,3253236258,5333086⟩,
  ⟨275,277,10,.progression 16,3250931403,5408931⟩,
  ⟨277,278,9,.progression 16,3233883808,5480357⟩,
  ⟨278,279,9,.progression 16,3216424076,5561429⟩,
  ⟨279,281,9,.progression 16,3540583236,6266740⟩,
  ⟨281,282,9,.progression 16,2940480608,5325804⟩,
  ⟨282,283,8,.progression 16,3456979110,6430831⟩,
  ⟨283,284,8,.progression 16,3205034825,6128928⟩,
  ⟨284,286,8,.progression 16,3268748698,6431000⟩,
  ⟨286,287,8,.progression 16,3592510464,7301942⟩,
  ⟨287,288,8,.progression 16,3069464768,6453122⟩,
  ⟨288,290,8,.progression 16,3457908717,7514291⟩,
  ⟨290,291,7,.progression 16,2731438754,6143546⟩,
  ⟨291,320,7,.progression 16,3640146392,8495295⟩,
  ⟨320,322,7,.progression 16,3022912473,7335080⟩,
  ⟨322,323,7,.progression 16,3040852120,7658594⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 8595 3942 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3942 8595 52024804686 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨323,325,7,.progression 16,3600334427,9435270⟩,
  ⟨325,326,7,.progression 16,3501152680,9575819⟩,
  ⟨326,327,7,.progression 16,3288240710,9365467⟩,
  ⟨327,328,7,.progression 16,3088819669,9163125⟩,
  ⟨328,330,6,.progression 16,3132595837,9685002⟩,
  ⟨330,331,6,.progression 16,3160172282,10210733⟩,
  ⟨331,332,6,.progression 16,3073630431,10383303⟩,
  ⟨332,334,6,.progression 16,3500796936,12351160⟩,
  ⟨334,335,6,.progression 16,3253797271,11997217⟩,
  ⟨335,336,6,.progression 16,3160499057,12185531⟩,
  ⟨336,340,5,.progression 16,3067182464,12378985⟩,
  ⟨340,341,5,.progression 16,3488317918,14732625⟩,
  ⟨341,345,5,.progression 16,3336212528,14758931⟩,
  ⟨345,349,5,.progression 15,2994453931,13883969⟩,
  ⟨349,352,5,.progression 15,3239998062,15684428⟩,
  ⟨352,384,5,.progression 15,3281446955,16590413⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 18749 8595 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 8595 18749 52360033136 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨384,389,5,.progression 15,2998299425,15880849⟩,
  ⟨389,394,5,.progression 15,3300856296,18245883⟩,
  ⟨394,398,5,.geometry,3344144214,19022113⟩,
  ⟨398,402,5,.geometry,3353432237,18064885⟩,
  ⟨402,407,5,.geometry,3297165121,16800943⟩,
  ⟨407,411,4,.geometry,3049328298,14756776⟩,
  ⟨411,418,4,.geometry,3257177470,14930514⟩,
  ⟨418,452,4,.geometry,3095743678,13468708⟩,
  ⟨452,458,4,.geometry,3419201703,14085714⟩,
  ⟨458,463,4,.geometry,3088656270,12050033⟩,
  ⟨463,470,4,.geometry,3157930799,11673622⟩,
  ⟨470,475,4,.geometry,3551807233,12421145⟩,
  ⟨475,482,4,.geometry,3200799983,10594973⟩,
  ⟨482,516,4,.geometry,3260601655,10206670⟩,
  ⟨516,522,4,.geometry,3184096389,9436840⟩,
  ⟨522,528,3,.geometry,3211749328,9017908⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 40917 18749 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 18749 40917 51991647675 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨528,533,3,.geometry,3532287354,9391483⟩,
  ⟨533,540,3,.geometry,3103531298,7818257⟩,
  ⟨540,546,3,.geometry,3176348381,7584212⟩,
  ⟨546,581,3,.geometry,3326641466,7522036⟩,
  ⟨581,589,3,.geometry,3330527429,7130513⟩,
  ⟨589,596,3,.geometry,3259737711,6604559⟩,
  ⟨596,604,3,.geometry,3387958056,6494945⟩,
  ⟨604,611,3,.geometry,3339320089,6061855⟩,
  ⟨611,647,2,.geometry,3212491358,5511432⟩,
  ⟨647,654,2,.geometry,3271693939,5324086⟩,
  ⟨654,662,2,.geometry,3221339750,4972570⟩,
  ⟨662,674,2,.geometry,3422658552,5005693⟩,
  ⟨674,716,2,.geometry,3296210071,4566200⟩,
  ⟨716,728,2,.geometry,3379547059,4433184⟩,
  ⟨728,769,2,.geometry,3322018946,4128406⟩,
  ⟨769,782,1,.geometry,3278724056,3857064⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 89305 40917 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 40917 89305 52957442010 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨782,795,1,.geometry,3421841694,3813616⟩,
  ⟨795,837,1,.geometry,3319276406,3504969⟩,
  ⟨837,852,1,.geometry,3336776080,3335991⟩,
  ⟨852,866,1,.geometry,3346973468,3166205⟩,
  ⟨866,910,1,.geometry,3337781790,2987755⟩,
  ⟨910,924,1,.geometry,3331647833,2821273⟩,
  ⟨924,968,1,.geometry,3447952663,2761949⟩,
  ⟨968,981,1,.geometry,3389926674,2566443⟩,
  ⟨981,1024,1,.geometry,3448109923,2466545⟩,
  ⟨1024,1037,1,.geometry,3346922877,2263229⟩,
  ⟨1037,1051,0,.geometry,3523363123,2252257⟩,
  ⟨1051,1097,0,.geometry,3379314594,2046728⟩,
  ⟨1097,1155,0,.geometry,3360711957,1928227⟩,
  ⟨1155,1182,0,.geometry,3479580051,1889235⟩,
  ⟨1182,1238,0,.geometry,3452668449,1774629⟩,
  ⟨1238,1291,0,.geometry,3482863000,1694819⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 194929 89305 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 89305 194929 54446984452 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1291,1345,0,.geometry,3430268344,1578943⟩,
  ⟨1345,1372,0,.geometry,3544077862,1542729⟩,
  ⟨1372,1377,0,.geometry,3474621510,1429134⟩,
  ⟨1377,1410,0,.geometry,3463285444,1347406⟩,
  ⟨1410,1415,0,.geometry,3559022802,1307333⟩,
  ⟨1415,1420,0,.geometry,3482856804,1208886⟩,
  ⟨1420,1425,0,.geometry,3590621656,1176514⟩,
  ⟨1425,1429,0,.geometry,3523380924,1089810⟩,
  ⟨1429,1433,0,.geometry,3531946558,1030510⟩,
  ⟨1433,1439,18,.geometry,3653090085,1008661⟩,
  ⟨1439,1443,18,.geometry,3667001091,958821⟩,
  ⟨1443,1476,18,.geometry,3623169915,896453⟩,
  ⟨1476,1480,18,.geometry,3615867144,846707⟩,
  ⟨1480,1485,18,.geometry,3580217618,792934⟩,
  ⟨1485,1490,18,.geometry,3613163231,757365⟩,
  ⟨1490,1495,18,.geometry,3689360617,730842⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 425493 194929 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 194929 425493 57059654653 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1495,1499,18,.geometry,3697654087,692372⟩,
  ⟨1499,1539,18,.geometry,3635297403,643034⟩,
  ⟨1539,1544,18,.geometry,3721659686,622059⟩,
  ⟨1544,1549,18,.geometry,3737846550,589807⟩,
  ⟨1549,1554,18,.geometry,3750917366,558671⟩,
  ⟨1554,1600,18,.geometry,3737457562,524996⟩,
  ⟨1600,1605,18,.geometry,3814037062,505341⟩,
  ⟨1605,1607,18,.geometry,1231511174,156780⟩,
  ⟨1607,1610,18,.off,2565466682,0⟩,
  ⟨1610,1615,18,.off,3818413988,0⟩,
  ⟨1615,1666,18,.off,3875852703,0⟩,
  ⟨1666,1671,18,.off,3917897917,0⟩,
  ⟨1671,1676,18,.off,3910863485,0⟩,
  ⟨1676,1729,18,.off,3994820570,0⟩,
  ⟨1729,1734,18,.off,4005638180,0⟩,
  ⟨1734,1739,18,.off,4057240388,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 884559 425493 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 425493 884559 57476867863 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1739,1795,18,.off,4085261104,0⟩,
  ⟨1795,1800,18,.off,4122046766,0⟩,
  ⟨1800,1856,18,.off,4176212450,0⟩,
  ⟨1856,1861,18,.off,4197098630,0⟩,
  ⟨1861,1920,17,.off,4298654527,0⟩,
  ⟨1920,1925,17,.off,4340319563,0⟩,
  ⟨1925,1985,17,.off,4284512294,0⟩,
  ⟨1985,1991,17,.off,4369798375,0⟩,
  ⟨1991,2051,17,.off,4370156910,0⟩,
  ⟨2051,2058,17,.off,4440696730,0⟩,
  ⟨2058,2122,17,.off,4495781869,0⟩,
  ⟨2122,2180,17,.off,4452085736,0⟩,
  ⟨2180,2184,17,.off,4554130754,0⟩,
  ⟨2184,2244,17,.off,4584941216,0⟩,
  ⟨2244,2306,17,.off,4625688781,0⟩,
  ⟨2306,2369,17,.off,4728043105,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1930871 884559 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 884559 1930871 70125428810 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2369,2433,17,.off,4740446782,0⟩,
  ⟨2433,2497,17,.off,4796129318,0⟩,
  ⟨2497,3526,17,.off,3832677520,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 2212243 1930871 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 1930871 2212243 13369253620 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M89_388 (atoms : Atoms) : Ideal.Paid params 89 388 140574035231 [] :=
  Ideal.Paid.append (o := params) (a := 89) (b := 182) (c := 388)
    (x := 75998313602) (y := 64575721629) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M47_388 (atoms : Atoms) : Ideal.Paid params 47 388 214104478448 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 89) (c := 388)
    (x := 73530443217) (y := 140574035231) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M89_388 atoms)

private theorem M388_1811 (atoms : Atoms) : Ideal.Paid params 388 1811 118961205622 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 835) (c := 1811)
    (x := 62144293272) (y := 56816912350) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1811_8595 (atoms : Atoms) : Ideal.Paid params 1811 8595 106296345722 [] :=
  Ideal.Paid.append (o := params) (a := 1811) (b := 3942) (c := 8595)
    (x := 54271541036) (y := 52024804686) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M388_8595 (atoms : Atoms) : Ideal.Paid params 388 8595 225257551344 [] :=
  Ideal.Paid.append (o := params) (a := 388) (b := 1811) (c := 8595)
    (x := 118961205622) (y := 106296345722) (xs := []) (ys := [])
    (by decide) (by decide) (M388_1811 atoms) (M1811_8595 atoms)

private theorem M47_8595 (atoms : Atoms) : Ideal.Paid params 47 8595 439362029792 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 388) (c := 8595)
    (x := 214104478448) (y := 225257551344) (xs := []) (ys := [])
    (by decide) (by decide) (M47_388 atoms) (M388_8595 atoms)

private theorem M8595_40917 (atoms : Atoms) : Ideal.Paid params 8595 40917 104351680811 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 18749) (c := 40917)
    (x := 52360033136) (y := 51991647675) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M40917_194929 (atoms : Atoms) : Ideal.Paid params 40917 194929 107404426462 [] :=
  Ideal.Paid.append (o := params) (a := 40917) (b := 89305) (c := 194929)
    (x := 52957442010) (y := 54446984452) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M8595_194929 (atoms : Atoms) : Ideal.Paid params 8595 194929 211756107273 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 40917) (c := 194929)
    (x := 104351680811) (y := 107404426462) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_40917 atoms) (M40917_194929 atoms)

private theorem M194929_884559 (atoms : Atoms) : Ideal.Paid params 194929 884559 114536522516 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 425493) (c := 884559)
    (x := 57059654653) (y := 57476867863) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M884559_2212243 (atoms : Atoms) : Ideal.Paid params 884559 2212243 83494682430 [] :=
  Ideal.Paid.append (o := params) (a := 884559) (b := 1930871) (c := 2212243)
    (x := 70125428810) (y := 13369253620) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M194929_2212243 (atoms : Atoms) : Ideal.Paid params 194929 2212243 198031204946 [] :=
  Ideal.Paid.append (o := params) (a := 194929) (b := 884559) (c := 2212243)
    (x := 114536522516) (y := 83494682430) (xs := []) (ys := [])
    (by decide) (by decide) (M194929_884559 atoms) (M884559_2212243 atoms)

private theorem M8595_2212243 (atoms : Atoms) : Ideal.Paid params 8595 2212243 409787312219 [] :=
  Ideal.Paid.append (o := params) (a := 8595) (b := 194929) (c := 2212243)
    (x := 211756107273) (y := 198031204946) (xs := []) (ys := [])
    (by decide) (by decide) (M8595_194929 atoms) (M194929_2212243 atoms)

private theorem M47_2212243 (atoms : Atoms) : Ideal.Paid params 47 2212243 849149342011 [] :=
  Ideal.Paid.append (o := params) (a := 47) (b := 8595) (c := 2212243)
    (x := 439362029792) (y := 409787312219) (xs := []) (ys := [])
    (by decide) (by decide) (M47_8595 atoms) (M8595_2212243 atoms)

private theorem budget : ticks 150358043387 ≤ params.sharpMainLo - ticks 849149342011 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 150358043387 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 849149342011) (amount := 150358043387)
    valid logRange (M47_2212243 atoms) budget

end Ideal.G586
