import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G328 and Blocks.VerifiedGroups.V328. -/
namespace Ideal.G328

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2884543729681265,2919158254437440,29,271906⟩
def heads : Array DesignQuote := #[
  ⟨1,4,8425792703087626361,2811444921246249997,6501587566386112509684703⟩,
  ⟨1,5,16323837291464403307,4453299238771947174,6039464920736119218555153⟩,
  ⟨2,5,21010270658937984063,5036249760500172239,5927918075234396700006641⟩,
  ⟨2,6,38286991126409704050,7912723181401232152,5578338229063819878484072⟩,
  ⟨2,7,61747504465834834055,11609662566032127817,5297479207354125679995854⟩,
  ⟨2,8,92424989991765491506,16195618267027039900,5089415367286789358872087⟩,
  ⟨3,8,139445558406051562022,21119308488257958094,5021796128286083378675133⟩,
  ⟨4,8,206351114364133857865,27240903893115005058,5005687327207472882388535⟩,
  ⟨5,8,279961091785619297106,33171452749448249839,5000933910495751752336751⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17899245249,646361365⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16708787145,567429188⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13931124413,402864503⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12542342377,331452048⟩,
  ⟨22,24,8,.progression 5,11947161903,303087294⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10912086181,256981910⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86448923576 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 5,9657564828,206646436⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8662046968,170367760⟩,
  ⟨35,66,7,.progression 4,8376780227,160500257⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7618034391,135744480⟩,
  ⟨70,72,7,.progression 4,7183063320,122591060⟩,
  ⟨72,75,7,.progression 3,6985847492,116765405⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6450990067,101271916⟩,
  ⟨79,80,7,.progression 3,6138863048,92815249⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5721009417,82118187⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67983020508 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 2,5247228934,70344599⟩,
  ⟨84,85,7,.progression 2,9981337318,128655233⟩,
  ⟨85,86,7,.progression 1,9426240251,116200669⟩,
  ⟨86,87,7,.progression 1,4504189300,53589855⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7891774800,85120014⟩,
  ⟨90,91,7,.progression 1,3715406620,38434506⟩,
  ⟨91,92,7,.progression 1,3661292997,37497109⟩,
  ⟨92,93,7,.progression 0,6788986294,65521586⟩,
  ⟨93,94,7,.progression 0,3243771960,30239239⟩,
  ⟨94,95,7,.progression 0,3125310816,28342411⟩,
  ⟨95,96,6,.progression 0,5994922841,52761118⟩,
  ⟨96,97,6,.progression 0,5661728685,47889867⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 0,10458720621,84032764⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80539540407 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2416947043,18311197⟩,
  ⟨129,130,6,.progression 12,6764955581,48668211⟩,
  ⟨130,131,6,.progression 12,6444571418,44769903⟩,
  ⟨131,132,6,.progression 12,2034881700,13615380⟩,
  ⟨132,133,6,.progression 12,3930864325,25704699⟩,
  ⟨133,134,6,.progression 12,5632299460,35770153⟩,
  ⟨134,135,6,.progression 12,3627066954,22549729⟩,
  ⟨135,136,6,.progression 12,1745928009,10614251⟩,
  ⟨136,137,6,.progression 12,6566229723,38605700⟩,
  ⟨137,138,6,.progression 12,1548627915,8844221⟩,
  ⟨138,139,6,.progression 12,4468808484,25072771⟩,
  ⟨139,140,6,.progression 12,4281424391,23593925⟩,
  ⟨140,141,6,.progression 11,4073962653,21986432⟩,
  ⟨141,142,6,.progression 11,3898804925,20459327⟩,
  ⟨142,143,6,.progression 11,3709155202,18885946⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61521979628 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4721878505,23417637⟩,
  ⟨144,145,6,.progression 11,5614706229,27117202⟩,
  ⟨145,146,6,.progression 11,3190685682,15007332⟩,
  ⟨146,147,6,.progression 11,3079827163,14260177⟩,
  ⟨147,148,6,.progression 11,2939856132,13356607⟩,
  ⟨148,149,6,.progression 11,2799414510,12496477⟩,
  ⟨149,150,6,.progression 11,4480118061,19744783⟩,
  ⟨150,151,6,.progression 11,5120369728,22274684⟩,
  ⟨151,152,6,.progression 11,4051066387,17430322⟩,
  ⟨152,153,6,.progression 11,3890163568,16629648⟩,
  ⟨153,154,6,.progression 11,2965961037,12612777⟩,
  ⟨154,155,6,.progression 10,4237632969,17938922⟩,
  ⟨155,156,6,.progression 10,2716849123,11324622⟩,
  ⟨156,157,6,.progression 10,4508372966,18448807⟩,
  ⟨157,158,5,.progression 10,3084990930,12466963⟩,
  ⟨158,159,5,.progression 10,3554185341,14227132⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61224832423 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3383755178,13424361⟩,
  ⟨160,161,5,.progression 10,3765313057,14848788⟩,
  ⟨161,162,5,.progression 10,4615660164,18140044⟩,
  ⟨162,163,5,.progression 10,3908819793,15351196⟩,
  ⟨163,192,5,.progression 10,2807839098,11046128⟩,
  ⟨192,193,5,.progression 10,3568372836,14101864⟩,
  ⟨193,194,5,.progression 10,3413695283,13580178⟩,
  ⟨194,195,5,.progression 10,3698912849,14823737⟩,
  ⟨195,196,5,.progression 10,2338627740,9498201⟩,
  ⟨196,197,5,.progression 10,5197173979,21428974⟩,
  ⟨197,198,5,.progression 10,3189395409,13373953⟩,
  ⟨198,199,5,.progression 10,4409381444,18826621⟩,
  ⟨199,200,5,.progression 10,3228060169,14101034⟩,
  ⟨200,201,5,.progression 10,3097010824,13816296⟩,
  ⟨201,202,5,.progression 10,3253484238,14886730⟩,
  ⟨202,256,5,.progression 10,3115062928,14625280⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 57226438374 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4064173663,19621414⟩,
  ⟨257,258,5,.progression 10,2861709206,14195940⟩,
  ⟨258,260,5,.progression 10,3719378106,19084446⟩,
  ⟨260,261,5,.progression 10,4032589997,21379915⟩,
  ⟨261,262,5,.progression 10,2953397796,16187635⟩,
  ⟨262,264,5,.progression 10,3041341307,17276980⟩,
  ⟨264,265,5,.progression 10,4793155346,28179849⟩,
  ⟨265,266,5,.progression 10,2987786940,18255768⟩,
  ⟨266,267,5,.progression 10,3435427149,21791588⟩,
  ⟨267,269,4,.progression 10,2738079794,18079767⟩,
  ⟨269,270,4,.progression 10,3679776823,25231041⟩,
  ⟨270,271,4,.progression 10,3679535739,26358546⟩,
  ⟨271,273,4,.progression 10,3532202698,26311698⟩,
  ⟨273,274,4,.progression 10,3681720046,28666649⟩,
  ⟨274,275,4,.progression 10,3378605914,27455685⟩,
  ⟨275,277,4,.progression 10,3381720997,28648047⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 56317326489 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3371770397,29855739⟩,
  ⟨278,279,4,.progression 10,3362385632,31078336⟩,
  ⟨279,281,4,.progression 10,3712019127,35910220⟩,
  ⟨281,282,3,.progression 10,3089916807,31173340⟩,
  ⟨282,283,3,.progression 10,3635456485,38448118⟩,
  ⟨283,284,3,.progression 9,3375304882,37304233⟩,
  ⟨284,286,3,.progression 9,3447411104,39706330⟩,
  ⟨286,287,3,.progression 9,3795162643,45740824⟩,
  ⟨287,288,3,.progression 9,3248208812,40962613⟩,
  ⟨288,290,3,.progression 9,3665499237,48251795⟩,
  ⟨290,291,3,.geometry,2901318471,38604056⟩,
  ⟨291,320,3,.geometry,3877840675,48826899⟩,
  ⟨320,322,3,.geometry,3230402744,38417625⟩,
  ⟨322,323,2,.geometry,3253196515,36737207⟩,
  ⟨323,325,2,.geometry,3853152249,41242623⟩,
  ⟨325,326,2,.geometry,3748523220,37905781⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 56187734739 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3521967584,33764045⟩,
  ⟨327,328,2,.geometry,3309739472,30085547⟩,
  ⟨328,330,2,.geometry,3359137659,28950561⟩,
  ⟨330,331,1,.geometry,3393618731,27681633⟩,
  ⟨331,332,1,.geometry,3303825797,25511697⟩,
  ⟨332,334,1,.geometry,3766612389,27574635⟩,
  ⟨334,335,1,.geometry,3504419766,24303459⟩,
  ⟨335,336,1,.geometry,3407584629,22370204⟩,
  ⟨336,340,1,.geometry,3312254825,20566284⟩,
  ⟨340,341,1,.geometry,3776745750,22211019⟩,
  ⟨341,345,1,.geometry,3621948391,20148330⟩,
  ⟨345,349,1,.geometry,3260359817,17133321⟩,
  ⟨349,352,1,.geometry,3537987296,17594662⟩,
  ⟨352,384,1,.geometry,3594134171,16907287⟩,
  ⟨384,389,0,.geometry,3294624048,14602922⟩,
  ⟨389,394,0,.geometry,3626852487,15266267⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 55956484685 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3674164952,14623471⟩,
  ⟨398,402,0,.geometry,3684128702,13887591⟩,
  ⟨402,407,0,.geometry,3622074527,12915921⟩,
  ⟨407,411,0,.geometry,3355262701,11344444⟩,
  ⟨411,418,0,.geometry,3590908611,11478008⟩,
  ⟨418,452,0,.geometry,3419541948,10354228⟩,
  ⟨452,458,0,.geometry,3784766090,10828559⟩,
  ⟨458,463,0,.geometry,3426308601,9263606⟩,
  ⟨463,470,0,.geometry,3510969312,8974236⟩,
  ⟨470,475,0,.geometry,3958263105,9548904⟩,
  ⟨475,482,0,.geometry,3575780025,8145013⟩,
  ⟨482,516,0,.geometry,3651912856,7846501⟩,
  ⟨516,522,0,.geometry,3575456854,7254685⟩,
  ⟨522,528,12,.geometry,3613854698,6932627⟩,
  ⟨528,533,12,.geometry,3977665606,7219818⟩,
  ⟨533,540,12,.geometry,3497696214,6010382⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 58075382796 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3582777523,5830458⟩,
  ⟨546,581,12,.geometry,3755643637,5782660⟩,
  ⟨581,589,12,.geometry,3763522461,5481673⟩,
  ⟨589,596,12,.geometry,3687116621,5077340⟩,
  ⟨596,604,12,.geometry,3836033888,4993074⟩,
  ⟨604,611,12,.geometry,3784883061,4660131⟩,
  ⟨611,647,12,.geometry,3645726257,4236988⟩,
  ⟨647,654,12,.geometry,3727650075,4092964⟩,
  ⟨654,662,12,.geometry,3685351156,3822732⟩,
  ⟨662,674,12,.geometry,3932689703,3848197⟩,
  ⟨674,716,12,.geometry,3804517082,3510332⟩,
  ⟨716,728,12,.geometry,3919026554,3408075⟩,
  ⟨728,769,12,.geometry,3870837075,3173774⟩,
  ⟨769,782,12,.geometry,3841069849,2965177⟩,
  ⟨782,795,12,.geometry,4033135932,2931778⟩,
  ⟨795,837,12,.geometry,3936761204,2694502⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 60873251933 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3983396730,2564599⟩,
  ⟨852,866,12,.geometry,4022772836,2434075⟩,
  ⟨866,910,12,.geometry,4039799977,2296890⟩,
  ⟨910,924,12,.geometry,4061487657,2168906⟩,
  ⟨924,968,12,.geometry,4234449612,2123302⟩,
  ⟨968,981,12,.geometry,4195348872,1973005⟩,
  ⟨981,1024,12,.geometry,4301285366,1896208⟩,
  ⟨1024,1032,11,.geometry,2748341515,1148909⟩,
  ⟨1032,1037,11,.off,1452397319,0⟩,
  ⟨1037,1051,11,.off,4434212693,0⟩,
  ⟨1051,1097,11,.off,4272151791,0⟩,
  ⟨1097,1155,11,.off,4268540658,0⟩,
  ⟨1155,1182,11,.off,4441319070,0⟩,
  ⟨1182,1238,11,.off,4429240992,0⟩,
  ⟨1238,1291,11,.off,4491199177,0⟩,
  ⟨1291,1345,11,.off,4447426649,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 63839976808 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4620787213,0⟩,
  ⟨1372,1377,11,.off,4556770013,0⟩,
  ⟨1377,1410,11,.off,4568693496,0⟩,
  ⟨1410,1415,11,.off,4724323274,0⟩,
  ⟨1415,1420,11,.off,4652389506,0⟩,
  ⟨1420,1423,11,.off,3988569185,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 271906 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 271906 27111532687 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148522560915 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67983020508) (y := 80539540407) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234971484491 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86448923576) (y := 148522560915) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 118451270797 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61224832423) (y := 57226438374) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 179973250425 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61521979628) (y := 118451270797) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 414944734916 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234971484491) (y := 179973250425) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 112144219424 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 56187734739) (y := 55956484685) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 168461545913 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 56317326489) (y := 112144219424) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 118948634729 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 58075382796) (y := 60873251933) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_271906 (atoms : Atoms) : Ideal.Paid params 98458 271906 90951509495 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 271906)
    (x := 63839976808) (y := 27111532687) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_271906 (atoms : Atoms) : Ideal.Paid params 20670 271906 209900144224 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 271906)
    (x := 118948634729) (y := 90951509495) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_271906 atoms)

private theorem M1996_271906 (atoms : Atoms) : Ideal.Paid params 1996 271906 378361690137 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 271906)
    (x := 168461545913) (y := 209900144224) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_271906 atoms)

private theorem M29_271906 (atoms : Atoms) : Ideal.Paid params 29 271906 793306425053 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 271906)
    (x := 414944734916) (y := 378361690137) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_271906 atoms)

private theorem budget : ticks 206622084865 ≤ params.sharpMainLo - ticks 793306425053 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 206622084865 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 793306425053) (amount := 206622084865)
    valid logRange (M29_271906 atoms) budget

end Ideal.G328
