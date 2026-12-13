import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G680 and Blocks.VerifiedGroups.V680. -/
namespace Ideal.G680

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3707399451888221295,3751888245310879950,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,283991525262594559,94759930322863139,7856166567585614203968521⟩,
  ⟨1,5,550195321537686060,150098734776503686,7297762571360166135549190⟩,
  ⟨2,5,708151771225476304,169747119279144599,7162975399857471774206593⟩,
  ⟨2,6,1290464148015136490,266698839328963726,6740562032023134981070418⟩,
  ⟨2,7,2081201383007841279,391304416997610530,6401187189489565249832807⟩,
  ⟨2,8,3115186785200250979,545874346291257185,6149774104982104501159683⟩,
  ⟨2,9,4427589474655672422,732100163188734328,5969114907927414783771107⟩,
  ⟨2,10,5995552788974495106,948380490437568376,5812878071052468829025613⟩,
  ⟨2,11,7865522249065079613,1196832517104885917,5692308362097349178262173⟩,
  ⟨2,12,10030347334610756124,1476871476571661596,5591016365368242976218430⟩,
  ⟨2,13,12479634683192244753,1787990893401277293,5500737003909524055490121⟩,
  ⟨2,14,15237724021922159896,2131050157459682031,5423689940712185525615220⟩,
  ⟨3,13,20879936529702307593,2606353009601225866,5316884006924315664109860⟩,
  ⟨3,14,25731309939060660712,3142433436567738801,5221283593402614061779239⟩,
  ⟨3,15,31186957751596807860,3732794243103889643,5140336442309253355190791⟩,
  ⟨4,15,55939533219371421804,5821887999837646980,5068122547262861376133058⟩,
  ⟨5,15,99383771898423317556,9088413026883819390,5032922795598561386577997⟩,
  ⟨6,15,175397508410291463844,14185312932181897884,5016754314064044315653483⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8672800543,156350966⟩,
  ⟨35,66,17,.progression 14,8386855965,146724084⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7626303500,122557825⟩,
  ⟨70,72,17,.progression 14,7190292133,109705674⟩,
  ⟨72,75,17,.progression 14,6992601195,104155080⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6456453121,89820663⟩,
  ⟨79,80,17,.progression 14,6143568432,81992056⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5724694315,72044750⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 13,5249749390,61504274⟩,
  ⟨84,85,17,.progression 12,9985107390,112282911⟩,
  ⟨85,86,17,.progression 11,9428629280,100985860⟩,
  ⟨86,87,17,.progression 11,4504860584,46425145⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87566465136 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 10,7890289854,72657455⟩,
  ⟨90,91,17,.progression 9,3714073969,32478518⟩,
  ⟨91,92,17,.progression 9,3659819864,31602688⟩,
  ⟨92,93,17,.progression 8,6784657654,54937254⟩,
  ⟨93,94,17,.progression 8,3241213029,25249255⟩,
  ⟨94,95,16,.progression 8,3122241211,23578918⟩,
  ⟨95,96,16,.progression 7,5987797859,43658437⟩,
  ⟨96,97,16,.progression 7,5653724647,39267014⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 7,10440399843,67929966⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2411830860,14702843⟩,
  ⟨129,130,16,.progression 6,6748273422,38865659⟩,
  ⟨130,131,16,.progression 5,6426999135,35562411⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66561811765 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2028706117,10722778⟩,
  ⟨132,133,16,.progression 5,3918118516,20124316⟩,
  ⟨133,134,16,.progression 5,5612424941,27771790⟩,
  ⟨134,135,16,.progression 5,3613447824,17389772⟩,
  ⟨135,136,16,.progression 5,1738921402,8121538⟩,
  ⟨136,137,16,.progression 4,6536972120,29054278⟩,
  ⟨137,138,16,.progression 4,1541035346,6530028⟩,
  ⟨138,139,16,.progression 4,4445493039,18260846⟩,
  ⟨139,140,16,.progression 4,4257533527,16912000⟩,
  ⟨140,141,16,.progression 4,4049426585,15488432⟩,
  ⟨141,142,16,.progression 3,3873716221,14312149⟩,
  ⟨142,143,16,.progression 3,3683459753,13063899⟩,
  ⟨143,144,16,.progression 3,4686891108,16017485⟩,
  ⟨144,145,16,.progression 3,5570022644,18307507⟩,
  ⟨145,146,16,.progression 3,3163277410,9977945⟩,
  ⟨146,147,16,.progression 2,3052039702,9346434⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62022887452 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,16,.progression 2,2911583593,8575276⟩,
  ⟨148,149,15,.progression 2,2770479295,7839238⟩,
  ⟨149,150,15,.progression 1,4429853214,12133950⟩,
  ⟨150,151,15,.progression 1,5057220358,13315104⟩,
  ⟨151,152,15,.progression 1,3996030421,10098462⟩,
  ⟨152,153,15,.progression 1,3833314640,9390091⟩,
  ⟨153,154,15,.progression 1,2918821143,6898192⟩,
  ⟨154,155,15,.progression 1,4164499076,9503995⟩,
  ⟨155,156,15,.progression 0,2666839973,5898060⟩,
  ⟨156,157,15,.progression 0,4417979595,9355892⟩,
  ⟨157,158,15,.progression 0,3019291014,6179892⟩,
  ⟨158,159,15,.progression 0,3475700906,6895513⟩,
  ⟨159,160,15,.progression 0,3305666393,6323723⟩,
  ⟨160,161,15,.progression 0,3674615261,6796124⟩,
  ⟨161,162,15,.progression 0,4499528168,8054211⟩,
  ⟨162,163,15,.progression 21,3805983210,6579805⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59081243788 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2730948507,4557734⟩,
  ⟨192,193,15,.progression 21,3466168249,5567951⟩,
  ⟨193,194,15,.progression 21,3311751052,5140604⟩,
  ⟨194,195,15,.progression 21,3584448338,5408504⟩,
  ⟨195,196,15,.progression 21,2262501982,3285347⟩,
  ⟨196,197,15,.progression 21,5019882889,7047094⟩,
  ⟨197,198,15,.progression 21,3075595925,4187025⟩,
  ⟨198,199,15,.progression 21,4245200131,5622456⟩,
  ⟨199,200,15,.progression 21,3101902634,3989817⟩,
  ⟨200,201,15,.progression 21,2970939393,3734893⟩,
  ⟨201,202,14,.progression 21,3113184737,3824481⟩,
  ⟨202,256,14,.progression 21,2972720302,3580650⟩,
  ⟨256,257,14,.progression 20,3867317065,4568210⟩,
  ⟨257,258,14,.progression 20,2715540081,3119290⟩,
  ⟨258,260,14,.progression 20,3517222358,3915335⟩,
  ⟨260,261,14,.progression 20,3800596877,4116741⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53827586652 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2773896609,2930474⟩,
  ⟨262,264,14,.progression 20,2845752179,2934895⟩,
  ⟨264,265,14,.progression 20,4468435751,4514660⟩,
  ⟨265,266,14,.progression 20,2773659768,2746111⟩,
  ⟨266,267,14,.progression 20,3175866757,3091192⟩,
  ⟨267,269,14,.progression 20,2522691126,2418615⟩,
  ⟨269,270,14,.progression 20,3382072291,3205255⟩,
  ⟨270,271,14,.progression 20,3372002582,3161618⟩,
  ⟨271,273,14,.progression 20,3228283913,3005198⟩,
  ⟨273,274,14,.progression 20,3354338062,3105507⟩,
  ⟨274,275,14,.progression 19,3068457623,2823923⟩,
  ⟨275,277,14,.progression 19,3061498181,2768139⟩,
  ⟨277,278,14,.progression 19,3041737877,2705460⟩,
  ⟨278,279,14,.progression 19,3022484387,2652048⟩,
  ⟨279,281,14,.progression 19,3323642286,2881845⟩,
  ⟨281,282,14,.progression 19,2757581553,2370781⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50219716666 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3239012207,2766157⟩,
  ⟨283,284,14,.progression 19,3002232580,2553854⟩,
  ⟨284,286,14,.progression 19,3061161006,2599809⟩,
  ⟨286,287,14,.progression 19,3363411620,2858807⟩,
  ⟨287,288,14,.progression 19,2872873954,2450220⟩,
  ⟨288,290,14,.progression 19,3235494032,2774964⟩,
  ⟨290,291,14,.progression 19,2555640310,2209156⟩,
  ⟨291,320,13,.progression 19,3407891372,2976656⟩,
  ⟨320,322,13,.progression 19,2829963109,2505933⟩,
  ⟨322,323,13,.progression 19,2846679484,2558543⟩,
  ⟨323,325,13,.progression 19,3370330818,3083151⟩,
  ⟨325,326,13,.progression 19,3277367164,3061274⟩,
  ⟨326,327,13,.progression 19,3077951419,2937243⟩,
  ⟨327,328,12,.progression 19,2889020410,2823179⟩,
  ⟨328,330,11,.progression 19,2927806856,2935090⟩,
  ⟨330,331,11,.progression 19,2951588397,3045674⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 48952564448 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2868729178,3051885⟩,
  ⟨332,334,11,.progression 19,3265079786,3582715⟩,
  ⟨334,335,10,.progression 19,3031872557,3437474⟩,
  ⟨335,336,10,.progression 19,2940534024,3451711⟩,
  ⟨336,340,10,.progression 19,2850536815,3469461⟩,
  ⟨340,341,10,.progression 19,3241379853,4090241⟩,
  ⟨341,345,10,.progression 19,3099483748,4061470⟩,
  ⟨345,349,9,.progression 19,2781178854,3790502⟩,
  ⟨349,352,9,.progression 19,3006300755,4261481⟩,
  ⟨352,384,9,.progression 19,3041654326,4487684⟩,
  ⟨384,389,9,.progression 19,2776038527,4277177⟩,
  ⟨389,394,9,.progression 19,3052849109,4896346⟩,
  ⟨394,398,8,.progression 19,3087262121,5176290⟩,
  ⟨398,402,8,.progression 19,3089241834,5410464⟩,
  ⟨402,407,8,.progression 19,3030540742,5550470⟩,
  ⟨407,411,8,.progression 19,2801170923,5355464⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48032203987 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,8,.progression 19,2990727663,5983142⟩,
  ⟨418,452,8,.progression 19,2841188614,5937704⟩,
  ⟨452,458,7,.progression 19,3134126467,6860883⟩,
  ⟨458,463,7,.progression 19,2826679786,6482184⟩,
  ⟨463,470,7,.progression 19,2885392921,6927903⟩,
  ⟨470,475,7,.progression 19,3239655996,8153837⟩,
  ⟨475,482,7,.progression 18,2914297400,7674116⟩,
  ⟨482,516,7,.progression 18,2963174834,8160112⟩,
  ⟨516,522,7,.progression 18,2888140144,8309508⟩,
  ⟨522,528,7,.progression 18,2911064751,8753971⟩,
  ⟨528,533,6,.progression 18,3199830118,10078967⟩,
  ⟨533,540,6,.geometry,2808829356,8722619⟩,
  ⟨540,546,6,.geometry,2871988371,8461502⟩,
  ⟨546,581,6,.geometry,3004850090,8392133⟩,
  ⟨581,589,6,.geometry,3005205086,7955321⟩,
  ⟨589,596,6,.geometry,2938099565,7368529⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47547473593 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3046752121,7246235⟩,
  ⟨604,611,5,.geometry,2995153445,6763049⟩,
  ⟨611,647,5,.geometry,2873710311,6148957⟩,
  ⟨647,654,5,.geometry,2926547821,5939939⟩,
  ⟨654,662,5,.geometry,2881377955,5547762⟩,
  ⟨662,674,5,.geometry,3061302714,5584716⟩,
  ⟨674,716,5,.geometry,2948051736,5094386⟩,
  ⟨716,728,5,.geometry,3022418999,4945984⟩,
  ⟨728,769,5,.geometry,2970796862,4605951⟩,
  ⟨769,782,5,.geometry,2932903340,4303222⟩,
  ⟨782,795,4,.geometry,3061382031,4254748⟩,
  ⟨795,837,4,.geometry,2966477102,3910399⟩,
  ⟨837,852,4,.geometry,2978795586,3721875⟩,
  ⟨852,866,4,.geometry,2984406098,3532450⟩,
  ⟨866,910,4,.geometry,2972603209,3333358⟩,
  ⟨910,924,4,.geometry,2963398071,3147619⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 47664158051 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3062837323,3081432⟩,
  ⟨968,981,4,.geometry,3007153481,2863312⟩,
  ⟨981,1024,4,.geometry,3054397938,2751857⟩,
  ⟨1024,1037,4,.geometry,2960427142,2525023⟩,
  ⟨1037,1051,4,.geometry,3116120864,2512783⟩,
  ⟨1051,1097,3,.geometry,2987183203,2283479⟩,
  ⟨1097,1155,3,.geometry,2968996194,2151271⟩,
  ⟨1155,1182,3,.geometry,3072097100,2107768⟩,
  ⟨1182,1238,3,.geometry,3046379998,1979905⟩,
  ⟨1238,1291,3,.geometry,3070977228,1890864⟩,
  ⟨1291,1345,3,.geometry,3022481848,1761583⟩,
  ⟨1345,1372,3,.geometry,3120482496,1721181⟩,
  ⟨1372,1377,3,.geometry,3056979209,1594446⟩,
  ⟨1377,1410,3,.geometry,3044630998,1503264⟩,
  ⟨1410,1415,2,.geometry,3121879825,1458556⟩,
  ⟨1415,1420,2,.geometry,3043754919,1348721⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 48790315211 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3125729880,1312604⟩,
  ⟨1425,1429,2,.geometry,3054879042,1215870⟩,
  ⟨1429,1433,2,.geometry,3049467078,1149711⟩,
  ⟨1433,1439,2,.geometry,3151588665,1125335⟩,
  ⟨1439,1443,2,.geometry,3163634037,1069729⟩,
  ⟨1443,1476,1,.geometry,3124065913,1000148⟩,
  ⟨1476,1480,1,.geometry,3115031896,944647⟩,
  ⟨1480,1485,1,.geometry,3081480264,884654⟩,
  ⟨1485,1490,1,.geometry,3106904943,844970⟩,
  ⟨1490,1495,1,.geometry,3169248107,815379⟩,
  ⟨1495,1499,1,.geometry,3173092392,772460⟩,
  ⟨1499,1539,1,.geometry,3116216862,717414⟩,
  ⟨1539,1544,1,.geometry,3186711541,694013⟩,
  ⟨1544,1549,1,.geometry,3196851339,658030⟩,
  ⟨1549,1554,1,.geometry,3204176443,623292⟩,
  ⟨1554,1600,1,.geometry,3188670127,585723⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50222162508 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3240105504,563794⟩,
  ⟨1605,1610,0,.geometry,3210849590,529306⟩,
  ⟨1610,1615,0,.geometry,3212123700,501257⟩,
  ⟨1615,1666,0,.geometry,3243647173,479228⟩,
  ⟨1666,1671,0,.geometry,3261334416,456033⟩,
  ⟨1671,1676,0,.geometry,3237470463,428274⟩,
  ⟨1676,1729,0,.geometry,3288152269,411490⟩,
  ⟨1729,1734,0,.geometry,3277641354,387857⟩,
  ⟨1734,1739,0,.geometry,3299661710,369062⟩,
  ⟨1739,1795,0,.geometry,3301669572,348987⟩,
  ⟨1795,1800,0,.geometry,3309893569,330468⟩,
  ⟨1800,1856,0,.geometry,3331057797,313994⟩,
  ⟨1856,1861,0,.geometry,3324989729,295936⟩,
  ⟨1861,1920,0,.geometry,3394601346,285101⟩,
  ⟨1920,1925,21,.geometry,3423688028,271467⟩,
  ⟨1925,1985,21,.geometry,3365008326,252728⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 52728119528 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3416513399,242943⟩,
  ⟨1991,2051,21,.geometry,3400788116,228859⟩,
  ⟨2051,2058,21,.geometry,3438956735,218979⟩,
  ⟨2058,2122,21,.geometry,3464155411,208634⟩,
  ⟨2122,2131,21,.geometry,1867170374,107626⟩,
  ⟨2131,2180,21,.off,1544725835,0⟩,
  ⟨2180,2184,21,.off,3472332517,0⟩,
  ⟨2184,2244,21,.off,3476552086,0⟩,
  ⟨2244,2306,21,.off,3487513268,0⟩,
  ⟨2306,2369,21,.off,3543850887,0⟩,
  ⟨2369,2433,21,.off,3531708747,0⟩,
  ⟨2433,2497,21,.off,3551106727,0⟩,
  ⟨2497,2561,21,.off,3571939461,0⟩,
  ⟨2561,2625,21,.off,3586550830,0⟩,
  ⟨2625,2689,21,.off,3631271411,0⟩,
  ⟨2689,2754,21,.off,3661322240,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 52647465085 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3690374893,0⟩,
  ⟨2819,2884,21,.off,3725151844,0⟩,
  ⟨2884,3009,21,.off,3729677122,0⟩,
  ⟨3009,3076,21,.off,3782922247,0⟩,
  ⟨3076,3203,21,.off,3844051003,0⟩,
  ⟨3203,3328,21,.off,3866095527,0⟩,
  ⟨3328,3396,21,.off,3890643965,0⟩,
  ⟨3396,3530,21,.off,3960382586,0⟩,
  ⟨3530,3531,21,.off,3985453908,0⟩,
  ⟨3531,3532,21,.off,4067817728,0⟩,
  ⟨3532,3534,20,.off,4062903836,0⟩,
  ⟨3534,3535,20,.off,4116104677,0⟩,
  ⟨3535,3536,20,.off,4133076106,0⟩,
  ⟨3536,3538,20,.off,4183070904,0⟩,
  ⟨3538,3539,20,.off,4205754809,0⟩,
  ⟨3539,3541,20,.off,4217829198,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 63461310353 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4281282613,0⟩,
  ⟨3542,3543,20,.off,4301205764,0⟩,
  ⟨3543,3544,20,.off,1264840004,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 9847328381 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154128276901 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87566465136) (y := 66561811765) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121104131240 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62022887452) (y := 59081243788) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275232408141 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154128276901) (y := 121104131240) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104047303318 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53827586652) (y := 50219716666) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 96984768435 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 48952564448) (y := 48032203987) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 201032071753 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104047303318) (y := 96984768435) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 476264479894 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275232408141) (y := 201032071753) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95211631644 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47547473593) (y := 47664158051) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 99012477719 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 48790315211) (y := 50222162508) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 194224109363 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95211631644) (y := 99012477719) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 105375584613 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 52728119528) (y := 52647465085) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 73308638734 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 63461310353) (y := 9847328381) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 178684223347 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 105375584613) (y := 73308638734) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 372908332710 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 194224109363) (y := 178684223347) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 849172812604 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 476264479894) (y := 372908332710) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 150248270992 ≤ params.sharpMainLo - ticks 849172812604 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 150248270992 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 849172812604) (amount := 150248270992)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G680
