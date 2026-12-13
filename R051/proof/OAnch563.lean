import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G563 and Blocks.VerifiedGroups.V563. -/
namespace Ideal.G563

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨79491180437663907,83306757098671774,43,1337341⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1816505751072963715,606116394966026544,7358118311757671622181172⟩,
  ⟨1,5,3519235139746048659,960082006199467242,6835114804304307707859471⟩,
  ⟨2,5,4529577833339566418,1085759683895834950,6708872578367288831988715⟩,
  ⟨2,6,8254244386377933956,1705895503351725297,6313238459582524319215187⟩,
  ⟨2,7,13312066772067697749,2502914699881854689,5995378569276816078183464⟩,
  ⟨2,8,19925786666571902491,3491595970482307792,5759904027715720804846617⟩,
  ⟨2,9,28320357671697523591,4682758948366731914,5590697871685340333349624⟩,
  ⟨2,10,38349580939106644466,6066160685867871309,5444365799867527776443963⟩,
  ⟨2,11,50310537730787565871,7655343436556997688,5331439708538661517775252⟩,
  ⟨2,12,64157490976313578132,9446566836402473475,5236569202732165039037917⟩,
  ⟨3,12,106120307372153973960,13581668523309262013,5082483698903807335122206⟩,
  ⟨4,12,182231807544929238066,20188116792634235211,5035360530198426358905565⟩,
  ⟨5,12,305743755741742946871,29698542643469143889,5014491032931462327791028⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨23,24,12,.progression 10,11980742999,302129211⟩,
  ⟨24,25,13,.geometry,0,0⟩,
  ⟨25,27,12,.progression 9,10942828320,255820745⟩,
  ⟨27,28,13,.geometry,0,0⟩,
  ⟨28,29,13,.geometry,0,0⟩,
  ⟨29,31,12,.progression 9,9685391329,203851230⟩,
  ⟨31,32,13,.geometry,0,0⟩,
  ⟨32,33,13,.geometry,0,0⟩,
  ⟨33,35,12,.progression 8,8688149904,167019388⟩,
  ⟨35,66,12,.progression 8,8402390153,157060711⟩,
  ⟨66,67,13,.geometry,0,0⟩,
  ⟨67,70,12,.progression 8,7642333604,132068770⟩,
  ⟨70,72,12,.progression 7,7206611978,118514344⟩,
  ⟨72,75,12,.progression 7,7009056479,112647599⟩,
  ⟨75,76,13,.geometry,0,0⟩,
  ⟨76,79,12,.progression 7,6473278249,97499466⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 81 43 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 43 81 79577394479 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨79,80,12,.progression 6,6160614698,89162957⟩,
  ⟨80,81,13,.geometry,0,0⟩,
  ⟨81,82,12,.progression 6,5742043929,78395598⟩,
  ⟨82,83,13,.geometry,0,0⟩,
  ⟨83,84,12,.progression 5,5267451680,67025729⟩,
  ⟨84,85,12,.progression 5,10020905423,122329900⟩,
  ⟨85,86,12,.progression 5,9464860339,110284798⟩,
  ⟨86,87,12,.progression 5,4523143152,50833754⟩,
  ⟨87,88,13,.geometry,0,0⟩,
  ⟨88,89,13,.geometry,0,0⟩,
  ⟨89,90,11,.progression 4,7926529456,80206161⟩,
  ⟨90,91,11,.progression 4,3731373342,35984347⟩,
  ⟨91,92,11,.progression 4,3676927474,35047966⟩,
  ⟨92,93,11,.progression 4,6816980658,61349530⟩,
  ⟨93,94,11,.progression 3,3256841918,28338130⟩,
  ⟨94,95,11,.progression 3,3137650711,26488466⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 166 81 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 81 166 70510770116 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨95,96,11,.progression 3,6018588500,49149427⟩,
  ⟨96,97,11,.progression 3,5684482830,44395623⟩,
  ⟨97,98,13,.geometry,0,0⟩,
  ⟨98,99,11,.progression 3,10501860705,77318212⟩,
  ⟨99,128,13,.geometry,0,0⟩,
  ⟨128,129,11,.progression 2,2427189957,16761099⟩,
  ⟨129,130,11,.progression 2,6794350864,44401796⟩,
  ⟨130,131,11,.progression 1,6473086560,40700157⟩,
  ⟨131,132,11,.progression 1,2044075198,12313175⟩,
  ⟨132,133,11,.progression 1,3948869030,23162893⟩,
  ⟨133,134,11,.progression 1,5658579452,32070472⟩,
  ⟨134,135,11,.progression 1,3644234689,20135209⟩,
  ⟨135,136,11,.progression 1,1754325401,9433099⟩,
  ⟨136,137,11,.progression 0,6598666575,33884402⟩,
  ⟨137,138,11,.progression 0,1556480203,7629759⟩,
  ⟨138,139,11,.progression 0,4491875150,21365062⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 353 166 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 166 353 68029385499 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨139,140,11,.progression 0,4303971802,19818690⟩,
  ⟨140,141,11,.progression 0,4095934507,18187083⟩,
  ⟨141,142,11,.progression 0,3920290196,16874615⟩,
  ⟨142,143,10,.progression 0,3729409010,15521679⟩,
  ⟨143,144,10,.progression 16,4746031467,19140997⟩,
  ⟨144,145,10,.progression 16,5641220004,21864079⟩,
  ⟨145,146,10,.progression 16,3204309923,11907796⟩,
  ⟨146,147,10,.progression 16,3092025519,11190367⟩,
  ⟨147,148,10,.progression 16,2950250080,10321428⟩,
  ⟨148,149,10,.progression 16,2807992235,9492542⟩,
  ⟨149,150,10,.progression 16,4492006881,14775348⟩,
  ⟨150,151,10,.progression 16,5131307907,16356784⟩,
  ⟨151,152,10,.progression 16,4057361192,12531730⟩,
  ⟨152,153,10,.progression 16,3894348587,11752043⟩,
  ⟨153,154,10,.progression 16,2967385510,8726634⟩,
  ⟨154,155,10,.progression 16,4236977259,12163820⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 759 353 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 353 759 63501447714 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨155,156,10,.progression 16,2714975805,7656634⟩,
  ⟨156,157,10,.progression 16,4501815120,12421827⟩,
  ⟨157,158,10,.progression 15,3078962002,8260618⟩,
  ⟨158,159,10,.progression 15,3547085812,9272640⟩,
  ⟨159,160,10,.progression 15,3376807950,8569812⟩,
  ⟨160,161,10,.progression 15,3757366516,9283935⟩,
  ⟨161,162,10,.progression 15,4605633608,11097737⟩,
  ⟨162,163,10,.progression 15,3900065944,9179934⟩,
  ⟨163,192,10,.progression 15,2801371621,6469355⟩,
  ⟨192,193,10,.progression 15,3559883398,8065978⟩,
  ⟨193,194,10,.progression 15,3405319240,7597042⟩,
  ⟨194,195,10,.progression 15,3689589655,8136416⟩,
  ⟨195,196,10,.progression 15,2332497971,5074518⟩,
  ⟨196,197,10,.progression 15,5183036035,11167226⟩,
  ⟨197,198,10,.progression 15,3180397308,6806706⟩,
  ⟨198,199,10,.progression 15,4396494600,9372263⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1643 759 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 759 1643 58169735226 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨199,200,10,.progression 14,3218232095,6729670⟩,
  ⟨200,201,10,.progression 14,3087245003,6352958⟩,
  ⟨201,202,10,.progression 14,3242808123,6569317⟩,
  ⟨202,256,10,.progression 14,3104440215,6210094⟩,
  ⟨256,257,10,.progression 14,4049750275,8015606⟩,
  ⟨257,258,9,.progression 14,2849578952,5599903⟩,
  ⟨258,260,9,.progression 14,3696973211,7229910⟩,
  ⟨260,261,9,.progression 14,4001311836,7810384⟩,
  ⟨261,262,9,.progression 14,2925258454,5713541⟩,
  ⟨262,264,9,.progression 14,3006504347,5891267⟩,
  ⟨264,265,9,.progression 14,4729266475,9316972⟩,
  ⟨265,266,9,.progression 14,2941569806,5844288⟩,
  ⟨266,267,9,.progression 14,3374998614,6775961⟩,
  ⟨267,269,9,.progression 14,2686737891,5465239⟩,
  ⟨269,270,9,.progression 14,3609470887,7444736⟩,
  ⟨270,271,8,.progression 14,3604790421,7577170⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3577 1643 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1643 3577 54237483621 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨271,273,8,.progression 14,3456108490,7402136⟩,
  ⟨273,274,8,.progression 14,3597113814,7883975⟩,
  ⟨274,275,8,.progression 14,3296111571,7399884⟩,
  ⟨275,277,8,.progression 14,3294260973,7582091⟩,
  ⟨277,278,8,.progression 14,3279195278,7761823⟩,
  ⟨278,279,7,.progression 14,3261485607,7951603⟩,
  ⟨279,281,7,.progression 14,3590046823,9045511⟩,
  ⟨281,282,7,.progression 14,2981451568,7750215⟩,
  ⟨282,283,7,.progression 14,3505718907,9435708⟩,
  ⟨283,284,7,.progression 14,3252897498,9058876⟩,
  ⟨284,286,7,.progression 14,3320350806,9569465⟩,
  ⟨286,287,7,.progression 14,3652724261,10940127⟩,
  ⟨287,288,7,.progression 14,3124021610,9729564⟩,
  ⟨288,290,6,.progression 14,3518594528,11392236⟩,
  ⟨290,291,6,.progression 14,2779339595,9361898⟩,
  ⟨291,320,6,.progression 14,3706713914,13008339⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7797 3577 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3577 7797 53761408694 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨320,322,6,.progression 14,3080632923,11283272⟩,
  ⟨322,323,6,.progression 14,3101313367,11827382⟩,
  ⟨323,325,6,.progression 14,3675022659,14626455⟩,
  ⟨325,326,5,.progression 14,3571828035,14898727⟩,
  ⟨326,327,5,.progression 14,3352670288,14617002⟩,
  ⟨327,328,5,.progression 14,3147450127,14341798⟩,
  ⟨328,330,5,.progression 14,3191057680,15197834⟩,
  ⟨330,331,5,.progression 14,3221201921,16061919⟩,
  ⟨331,332,5,.progression 14,3135079356,16369693⟩,
  ⟨332,334,5,.progression 14,3573194329,19510258⟩,
  ⟨334,335,5,.progression 13,3323445627,18973343⟩,
  ⟨335,336,5,.progression 13,3230561769,19254380⟩,
  ⟨336,340,5,.progression 13,3139103658,19544652⟩,
  ⟨340,341,4,.progression 13,3574185405,23244831⟩,
  ⟨341,345,4,.progression 13,3419751177,23271880⟩,
  ⟨345,349,4,.geometry,3070786337,21215315⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 17007 7797 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7797 17007 53081523399 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨349,352,4,.geometry,3324060725,21786569⟩,
  ⟨352,384,4,.geometry,3368142459,20935429⟩,
  ⟨384,389,4,.geometry,3079098781,18082051⟩,
  ⟨389,394,4,.geometry,3391473482,18903436⟩,
  ⟨394,398,4,.geometry,3437846295,18107494⟩,
  ⟨398,402,4,.geometry,3449310143,17196292⟩,
  ⟨402,407,4,.geometry,3393429966,15993122⟩,
  ⟨407,411,3,.geometry,3143981901,14047242⟩,
  ⟨411,418,3,.geometry,3358811395,14212626⟩,
  ⟨418,452,3,.geometry,3192843865,12821107⟩,
  ⟨452,458,3,.geometry,3527052590,13408446⟩,
  ⟨458,463,3,.geometry,3186648094,11470645⟩,
  ⟨463,470,3,.geometry,3258717708,11112332⟩,
  ⟨470,475,3,.geometry,3665883026,11823913⟩,
  ⟨475,482,3,.geometry,3304268111,10085547⟩,
  ⟨482,516,3,.geometry,3366718043,9715914⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 37114 17007 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 17007 37114 53687988749 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨516,522,3,.geometry,3288431534,8983099⟩,
  ⟨522,528,2,.geometry,3315073838,8584310⟩,
  ⟨528,533,2,.geometry,3645072768,8939923⟩,
  ⟨533,540,2,.geometry,3201860624,7442341⟩,
  ⟨540,546,2,.geometry,3276178974,7219549⟩,
  ⟨546,581,2,.geometry,3430308755,7160363⟩,
  ⟨581,589,2,.geometry,3433395530,6787665⟩,
  ⟨589,596,1,.geometry,3359029030,6287000⟩,
  ⟨596,604,1,.geometry,3487073534,6182656⟩,
  ⟨604,611,1,.geometry,3432917088,5770390⟩,
  ⟨611,647,1,.geometry,3298797486,5246433⟩,
  ⟨647,654,1,.geometry,3364730829,5068094⟩,
  ⟨654,662,1,.geometry,3318199096,4733480⟩,
  ⟨662,674,1,.geometry,3531501411,4765010⟩,
  ⟨674,716,1,.geometry,3406992660,4346649⟩,
  ⟨716,728,1,.geometry,3499506510,4220029⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 81003 37114 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 37114 81003 54390806658 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨728,769,1,.geometry,3446378653,3929905⟩,
  ⟨769,782,1,.geometry,3409365708,3671610⟩,
  ⟨782,795,0,.geometry,3567434686,3630251⟩,
  ⟨795,837,0,.geometry,3459253633,3336444⟩,
  ⟨837,852,0,.geometry,3476172965,3175591⟩,
  ⟨852,866,0,.geometry,3485414166,3013969⟩,
  ⟨866,910,0,.geometry,3474419376,2844099⟩,
  ⟨910,924,0,.geometry,3466562546,2685622⟩,
  ⟨924,968,0,.geometry,3586004800,2629150⟩,
  ⟨968,981,0,.geometry,3524037748,2443045⟩,
  ⟨981,1024,0,.geometry,3582820458,2347949⟩,
  ⟨1024,1037,0,.geometry,3475995402,2154409⟩,
  ⟨1037,1051,0,.geometry,3662606479,2143965⟩,
  ⟨1051,1097,0,.geometry,3523072737,1948319⟩,
  ⟨1097,1155,0,.geometry,3514237840,1835515⟩,
  ⟨1155,1182,0,.geometry,3650089575,1798398⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 176807 81003 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 81003 176807 56347455013 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1182,1238,0,.geometry,3633651870,1689302⟩,
  ⟨1238,1291,16,.geometry,3669831957,1613330⟩,
  ⟨1291,1345,16,.geometry,3610831577,1503025⟩,
  ⟨1345,1372,16,.geometry,3726795545,1468553⟩,
  ⟨1372,1377,16,.geometry,3649820174,1360420⟩,
  ⟨1377,1410,16,.geometry,3633944974,1282621⟩,
  ⟨1410,1415,16,.geometry,3730063907,1244475⟩,
  ⟨1415,1420,16,.geometry,3645934115,1150762⟩,
  ⟨1420,1425,16,.geometry,3754109205,1119946⟩,
  ⟨1425,1429,16,.geometry,3679134563,1037411⟩,
  ⟨1429,1433,16,.geometry,3683214622,980963⟩,
  ⟨1433,1439,16,.geometry,3817967393,960165⟩,
  ⟨1439,1443,16,.geometry,3844462135,912720⟩,
  ⟨1443,1476,16,.geometry,3810915034,853352⟩,
  ⟨1476,1480,16,.geometry,3816010242,805997⟩,
  ⟨1480,1485,16,.geometry,3791620260,754810⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 385936 176807 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 176807 385936 59517045425 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1485,1490,16,.geometry,3840147048,720951⟩,
  ⟨1490,1495,16,.geometry,3935887397,695704⟩,
  ⟨1495,1497,16,.geometry,2145258968,361721⟩,
  ⟨1497,1499,16,.off,1813759183,0⟩,
  ⟨1499,1539,16,.off,3908730451,0⟩,
  ⟨1539,1544,16,.off,4017922893,0⟩,
  ⟨1544,1549,16,.off,4052554631,0⟩,
  ⟨1549,1554,16,.off,4084467270,0⟩,
  ⟨1554,1600,16,.off,4088231179,0⟩,
  ⟨1600,1605,16,.off,4191238502,0⟩,
  ⟨1605,1610,16,.off,4193140902,0⟩,
  ⟨1610,1615,16,.off,4236629105,0⟩,
  ⟨1615,1666,15,.off,4314656312,0⟩,
  ⟨1666,1671,15,.off,4352245413,0⟩,
  ⟨1671,1676,15,.off,4334956648,0⟩,
  ⟨1676,1729,15,.off,4418127068,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 802322 385936 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 385936 802322 61929731346 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1729,1734,15,.off,4419897294,0⟩,
  ⟨1734,1739,15,.off,4466239423,0⟩,
  ⟨1739,1795,15,.off,4486196698,0⟩,
  ⟨1795,1800,15,.off,4515336384,0⟩,
  ⟨1800,1856,15,.off,4562995276,0⟩,
  ⟨1856,1861,15,.off,4573945640,0⟩,
  ⟨1861,1920,15,.off,4690135515,0⟩,
  ⟨1920,1925,15,.off,4757279680,0⟩,
  ⟨1925,1985,15,.off,4718035924,0⟩,
  ⟨1985,1991,15,.off,4835096567,0⟩,
  ⟨1991,3523,15,.off,2280809352,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1337341 802322 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 802322 1337341 48305967753 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M81_353 (atoms : Atoms) : Ideal.Paid params 81 353 138540155615 [] :=
  Ideal.Paid.append (o := params) (a := 81) (b := 166) (c := 353)
    (x := 70510770116) (y := 68029385499) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M43_353 (atoms : Atoms) : Ideal.Paid params 43 353 218117550094 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 81) (c := 353)
    (x := 79577394479) (y := 138540155615) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M81_353 atoms)

private theorem M353_1643 (atoms : Atoms) : Ideal.Paid params 353 1643 121671182940 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 759) (c := 1643)
    (x := 63501447714) (y := 58169735226) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1643_7797 (atoms : Atoms) : Ideal.Paid params 1643 7797 107998892315 [] :=
  Ideal.Paid.append (o := params) (a := 1643) (b := 3577) (c := 7797)
    (x := 54237483621) (y := 53761408694) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M353_7797 (atoms : Atoms) : Ideal.Paid params 353 7797 229670075255 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 1643) (c := 7797)
    (x := 121671182940) (y := 107998892315) (xs := []) (ys := [])
    (by decide) (by decide) (M353_1643 atoms) (M1643_7797 atoms)

private theorem M43_7797 (atoms : Atoms) : Ideal.Paid params 43 7797 447787625349 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 353) (c := 7797)
    (x := 218117550094) (y := 229670075255) (xs := []) (ys := [])
    (by decide) (by decide) (M43_353 atoms) (M353_7797 atoms)

private theorem M17007_81003 (atoms : Atoms) : Ideal.Paid params 17007 81003 108078795407 [] :=
  Ideal.Paid.append (o := params) (a := 17007) (b := 37114) (c := 81003)
    (x := 53687988749) (y := 54390806658) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7797_81003 (atoms : Atoms) : Ideal.Paid params 7797 81003 161160318806 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 17007) (c := 81003)
    (x := 53081523399) (y := 108078795407) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M17007_81003 atoms)

private theorem M81003_385936 (atoms : Atoms) : Ideal.Paid params 81003 385936 115864500438 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 176807) (c := 385936)
    (x := 56347455013) (y := 59517045425) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M385936_1337341 (atoms : Atoms) : Ideal.Paid params 385936 1337341 110235699099 [] :=
  Ideal.Paid.append (o := params) (a := 385936) (b := 802322) (c := 1337341)
    (x := 61929731346) (y := 48305967753) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M81003_1337341 (atoms : Atoms) : Ideal.Paid params 81003 1337341 226100199537 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 385936) (c := 1337341)
    (x := 115864500438) (y := 110235699099) (xs := []) (ys := [])
    (by decide) (by decide) (M81003_385936 atoms) (M385936_1337341 atoms)

private theorem M7797_1337341 (atoms : Atoms) : Ideal.Paid params 7797 1337341 387260518343 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 81003) (c := 1337341)
    (x := 161160318806) (y := 226100199537) (xs := []) (ys := [])
    (by decide) (by decide) (M7797_81003 atoms) (M81003_1337341 atoms)

private theorem M43_1337341 (atoms : Atoms) : Ideal.Paid params 43 1337341 835048143692 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 7797) (c := 1337341)
    (x := 447787625349) (y := 387260518343) (xs := []) (ys := [])
    (by decide) (by decide) (M43_7797 atoms) (M7797_1337341 atoms)

private theorem budget : ticks 164587476782 ≤ params.sharpMainLo - ticks 835048143692 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 164587476782 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 835048143692) (amount := 164587476782)
    valid logRange (M43_1337341 atoms) budget

end Ideal.G563
