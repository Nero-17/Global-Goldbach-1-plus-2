import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G613 and Blocks.VerifiedGroups.V613. -/
namespace Ideal.G613

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨608326451200000000,632659509248000000,53,3079677⟩
def heads : Array DesignQuote := #[
  ⟨1,4,687604292295647628,229434068202132173,7705086454141948142685493⟩,
  ⟨1,5,1332140680195037356,363421155275555817,7157420995391662612935789⟩,
  ⟨2,5,1714587054498970829,410994098551063538,7025225884658835071272067⟩,
  ⟨2,6,3124489990262323529,645734958685036367,6610935850130063043379511⟩,
  ⟨2,7,5039034138328605793,947431725533509381,6278087446320622268833354⟩,
  ⟨2,8,7542534188856785082,1321678599488848457,6031509228411500766606705⟩,
  ⟨2,9,10720142114765690801,1772571151113537968,5854324246389149937050703⟩,
  ⟨2,10,14516517050842720096,2296232103413921028,5701091963813820943835579⟩,
  ⟨2,11,19044113550048744372,2897787624161215697,5582840902910534464370385⟩,
  ⟨2,12,24285618678876126882,3575821868241409446,5483496829029692394012266⟩,
  ⟨2,13,30215867889095680302,4329108550245977551,5394953608989751550856440⟩,
  ⟨2,14,36893792875890822634,5159728436934082530,5319388219958587497411473⟩,
  ⟨3,13,50554797043478441746,6310538348078559019,5214636246261088672519540⟩,
  ⟨3,14,62301010967379970880,7608503773162746744,5120874302073745753370952⟩,
  ⟨4,14,110462143423248718403,11710739997837876220,5056818610071679731553018⟩,
  ⟨5,14,193323463945334977652,17990222471572771112,5026351457325279645840675⟩,
  ⟨6,14,334530790576189399429,27523334984840586433,5012755516230118110835847⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨30,31,16,.progression 13,9684084956,198021817⟩,
  ⟨31,32,17,.geometry,0,0⟩,
  ⟨32,33,17,.geometry,0,0⟩,
  ⟨33,35,16,.progression 13,8687164649,162027280⟩,
  ⟨35,66,16,.progression 13,8401495984,152463692⟩,
  ⟨66,67,17,.geometry,0,0⟩,
  ⟨67,70,16,.progression 12,7641681176,128327528⟩,
  ⟨70,72,16,.progression 11,7206097375,115086861⟩,
  ⟨72,75,16,.progression 11,7008603798,109350380⟩,
  ⟨75,76,17,.geometry,0,0⟩,
  ⟨76,79,15,.progression 10,6472193260,94375435⟩,
  ⟨79,80,15,.progression 10,6158729486,86163208⟩,
  ⟨80,81,17,.geometry,0,0⟩,
  ⟨81,82,15,.progression 9,5739081896,75635086⟩,
  ⟨82,83,17,.geometry,0,0⟩,
  ⟨83,84,15,.progression 8,5263262084,64495548⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 101 53 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 53 101 73448341499 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨84,85,15,.progression 8,10011188022,117619917⟩,
  ⟨85,86,15,.progression 8,9453689655,105933829⟩,
  ⟨86,87,15,.progression 7,4517007741,48702456⟩,
  ⟨87,88,17,.geometry,0,0⟩,
  ⟨88,89,17,.geometry,0,0⟩,
  ⟨89,90,15,.progression 7,7912546030,76478443⟩,
  ⟨90,91,15,.progression 6,3724783233,34251549⟩,
  ⟨91,92,15,.progression 6,3670431343,33335160⟩,
  ⟨92,93,15,.progression 6,6804915550,58109094⟩,
  ⟨93,94,15,.progression 5,3251070570,26728631⟩,
  ⟨94,95,15,.progression 5,3132084274,24959166⟩,
  ⟨95,96,15,.progression 5,6007896228,46256374⟩,
  ⟨96,97,15,.progression 5,5674363124,41707588⟩,
  ⟨97,98,17,.geometry,0,0⟩,
  ⟨98,99,15,.progression 5,10483101674,72434161⟩,
  ⟨99,128,17,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 210 101 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 101 210 75329593812 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨128,129,15,.progression 4,2422837427,15691607⟩,
  ⟨129,130,15,.progression 4,6782118979,41568077⟩,
  ⟨130,131,15,.progression 4,6461397205,38140138⟩,
  ⟨131,132,15,.progression 4,2040370021,11562716⟩,
  ⟨132,133,15,.progression 3,3941692321,21719367⟩,
  ⟨133,134,14,.progression 3,5646576917,29984946⟩,
  ⟨134,135,14,.progression 3,3635625702,18781698⟩,
  ⟨135,136,14,.progression 3,1749698512,8774963⟩,
  ⟨136,137,14,.progression 3,6578157931,31504650⟩,
  ⟨137,138,14,.progression 2,1550904691,7088289⟩,
  ⟨138,139,14,.progression 2,4474288833,19805605⟩,
  ⟨139,140,14,.progression 2,4285471126,18324777⟩,
  ⟨140,141,14,.progression 1,4076415735,16756145⟩,
  ⟨141,142,14,.progression 1,3899906254,15473354⟩,
  ⟨142,143,14,.progression 1,3708786303,14150373⟩,
  ⟨143,144,14,.progression 1,4719643847,17382526⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 448 210 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 210 448 66300601035 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨144,145,14,.progression 1,5609659997,19911911⟩,
  ⟨145,146,14,.progression 1,3186254641,10881029⟩,
  ⟨146,147,14,.progression 0,3074517310,10206243⟩,
  ⟨147,148,14,.progression 0,2933431689,9378072⟩,
  ⟨148,149,14,.progression 0,2791864680,8587754⟩,
  ⟨149,150,14,.progression 0,4466038762,13315608⟩,
  ⟨150,151,14,.progression 0,5101399630,14667875⟩,
  ⟨151,152,14,.progression 0,4033493315,11173929⟩,
  ⟨152,153,14,.progression 0,3871265646,10429017⟩,
  ⟨153,154,14,.progression 20,2949630651,7683681⟩,
  ⟨154,155,14,.progression 20,4211370891,10541106⟩,
  ⟨155,156,14,.progression 20,2698429092,6545648⟩,
  ⟨156,157,14,.progression 20,4474047122,10412820⟩,
  ⟨157,158,13,.progression 20,3059425829,6895225⟩,
  ⟨158,159,13,.progression 20,3522371993,7713059⟩,
  ⟨159,160,13,.progression 20,3350620825,7096563⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 964 448 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 448 964 59499261613 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨160,161,13,.progression 20,3725227635,7652521⟩,
  ⟨161,162,13,.progression 20,4562337213,9102377⟩,
  ⟨162,163,13,.progression 20,3859868704,7489277⟩,
  ⟨163,192,13,.progression 20,2770123829,5251473⟩,
  ⟨192,193,13,.progression 20,3516649465,6509244⟩,
  ⟨193,194,13,.progression 20,3360689788,6096150⟩,
  ⟨194,195,13,.progression 20,3638095822,6496458⟩,
  ⟨195,196,13,.progression 19,2297002136,3972338⟩,
  ⟨196,197,13,.progression 19,5097810130,8542849⟩,
  ⟨197,198,13,.progression 19,3124192631,5089232⟩,
  ⟨198,199,13,.progression 19,4313447106,6852253⟩,
  ⟨199,200,13,.progression 19,3152789108,4878161⟩,
  ⟨200,201,13,.progression 19,3020540134,4579517⟩,
  ⟨201,202,13,.progression 19,3167942047,4705032⟩,
  ⟨202,256,13,.progression 19,3028212224,4419668⟩,
  ⟨256,257,13,.progression 19,3943975701,5666771⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2095 964 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 964 2095 56676206994 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨257,258,13,.progression 19,2772403690,3934082⟩,
  ⟨258,260,13,.progression 19,3595776318,5040599⟩,
  ⟨260,261,13,.progression 19,3890652500,5406281⟩,
  ⟨261,262,13,.progression 19,2843507687,3926826⟩,
  ⟨262,264,13,.progression 19,2921527074,4018927⟩,
  ⟨264,265,13,.progression 18,4594124871,6204299⟩,
  ⟨265,266,13,.progression 18,2856462191,3788635⟩,
  ⟨266,267,13,.progression 18,3276148479,4281213⟩,
  ⟨267,269,13,.progression 18,2607019343,3363413⟩,
  ⟨269,270,13,.progression 18,3501067698,4474290⟩,
  ⟨270,271,13,.progression 18,3497755026,4433034⟩,
  ⟨271,273,13,.progression 18,3354970941,4230548⟩,
  ⟨273,274,13,.progression 18,3493653296,4391578⟩,
  ⟨274,275,13,.progression 18,3202959266,4024128⟩,
  ⟨275,277,12,.progression 18,3201730318,4031273⟩,
  ⟨277,278,12,.progression 18,3185999207,4032707⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 4562 2095 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2095 4562 52865339738 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨278,279,11,.progression 18,3168268118,4043590⟩,
  ⟨279,281,11,.progression 18,3486346411,4500790⟩,
  ⟨281,282,11,.progression 18,2894467475,3784102⟩,
  ⟨282,283,11,.progression 18,3402297960,4518860⟩,
  ⟨283,284,10,.progression 18,3154167911,4263681⟩,
  ⟨284,286,10,.progression 18,3216286363,4432105⟩,
  ⟨286,287,10,.progression 18,3534117487,4983745⟩,
  ⟨287,288,10,.progression 18,3018920293,4364596⟩,
  ⟨288,290,10,.progression 18,3400241097,5041513⟩,
  ⟨290,291,9,.progression 18,2684694229,4090735⟩,
  ⟨291,320,9,.progression 18,3577768470,5615865⟩,
  ⟨320,322,9,.progression 18,2971037096,4815387⟩,
  ⟨322,323,9,.progression 18,2988594793,4997538⟩,
  ⟨323,325,8,.progression 18,3537848026,6120905⟩,
  ⟨325,326,8,.progression 18,3437053459,6176689⟩,
  ⟨326,327,8,.progression 18,3224981616,6011364⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 9948 4562 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 4562 9948 51774852269 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨327,328,8,.progression 18,3026424508,5855071⟩,
  ⟨328,330,8,.progression 18,3067138146,6163025⟩,
  ⟨330,331,8,.progression 18,3094783842,6472129⟩,
  ⟨331,332,7,.progression 18,3009806552,6557886⟩,
  ⟨332,334,7,.progression 18,3425376541,7775914⟩,
  ⟨334,335,7,.progression 18,3181028414,7530860⟩,
  ⟨335,336,7,.progression 18,3087088312,7628334⟩,
  ⟨336,340,7,.progression 18,2994544198,7730099⟩,
  ⟨340,341,7,.progression 18,3407367370,9179544⟩,
  ⟨341,345,7,.progression 18,3260480118,9177104⟩,
  ⟨345,349,7,.progression 18,2928088649,8619286⟩,
  ⟨349,352,6,.progression 18,3168985915,9744595⟩,
  ⟨352,384,6,.progression 18,3207316957,10314682⟩,
  ⟨384,389,6,.progression 18,2928319019,9880093⟩,
  ⟨389,394,6,.progression 18,3221455169,11357619⟩,
  ⟨394,398,6,.progression 18,3261014970,12056369⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 21703 9948 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 9948 21703 50405261290 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨398,402,6,.progression 17,3267359506,12622039⟩,
  ⟨402,407,5,.progression 17,3208216358,12962197⟩,
  ⟨407,411,5,.progression 17,2965307875,12518296⟩,
  ⟨411,418,5,.progression 17,3165867127,13997947⟩,
  ⟨418,452,5,.progression 17,3007473215,13902596⟩,
  ⟨452,458,5,.geometry,3319926309,14771341⟩,
  ⟨458,463,5,.geometry,2997311583,12636573⟩,
  ⟨463,470,5,.geometry,3062786344,12241840⟩,
  ⟨470,475,5,.geometry,3442694903,13025748⟩,
  ⟨475,482,5,.geometry,3100526840,11110687⟩,
  ⟨482,516,5,.geometry,3156371900,10703483⟩,
  ⟨516,522,5,.geometry,3080252360,9896181⟩,
  ⟨522,528,4,.geometry,3103530287,9456858⟩,
  ⟨528,533,4,.geometry,3412467358,9848617⟩,
  ⟨533,540,4,.geometry,2997531738,8198813⟩,
  ⟨540,546,4,.geometry,3067097408,7953377⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 47365 21703 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 21703 47365 50540567704 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨546,581,4,.geometry,3211376263,7888174⟩,
  ⟨581,589,4,.geometry,3214247206,7477593⟩,
  ⟨589,596,4,.geometry,3145026899,6926038⟩,
  ⟨596,604,4,.geometry,3267760328,6811088⟩,
  ⟨604,611,4,.geometry,3219867157,6356918⟩,
  ⟨611,647,4,.geometry,3097016366,5779703⟩,
  ⟨647,654,3,.geometry,3158095888,5583237⟩,
  ⟨654,662,3,.geometry,3109964084,5214611⟩,
  ⟨662,674,3,.geometry,3304855229,5249346⟩,
  ⟨674,716,3,.geometry,3183292285,4788461⟩,
  ⟨716,728,3,.geometry,3264342540,4648971⟩,
  ⟨728,769,3,.geometry,3209347158,4329357⟩,
  ⟨769,782,3,.geometry,3169205921,4044808⟩,
  ⟨782,795,3,.geometry,3311106188,3999245⟩,
  ⟨795,837,3,.geometry,3215432877,3675574⟩,
  ⟨837,852,2,.geometry,3235950203,3498371⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 103380 47365 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 47365 103380 51403158087 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨852,866,2,.geometry,3240502996,3320321⟩,
  ⟨866,910,2,.geometry,3226098200,3133185⟩,
  ⟨910,924,2,.geometry,3214462721,2958600⟩,
  ⟨924,968,2,.geometry,3320566957,2896388⟩,
  ⟨968,981,2,.geometry,3258384844,2691366⟩,
  ⟨981,1024,2,.geometry,3307666591,2586604⟩,
  ⟨1024,1037,1,.geometry,3203158024,2373392⟩,
  ⟨1037,1051,1,.geometry,3366521530,2361887⟩,
  ⟨1051,1097,1,.geometry,3229789854,2146353⟩,
  ⟨1097,1155,1,.geometry,3212943759,2022084⟩,
  ⟨1155,1182,1,.geometry,3327604111,1981194⟩,
  ⟨1182,1238,1,.geometry,3302905237,1861009⟩,
  ⟨1238,1291,1,.geometry,3332868087,1777315⟩,
  ⟨1291,1345,1,.geometry,3283651104,1655798⟩,
  ⟨1345,1372,1,.geometry,3393785901,1617821⟩,
  ⟨1372,1377,1,.geometry,3328494497,1498698⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 225653 103380 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 103380 225653 52586286428 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1377,1410,1,.geometry,3318862028,1412991⟩,
  ⟨1410,1415,0,.geometry,3407097931,1370968⟩,
  ⟨1415,1420,0,.geometry,3324195377,1267728⟩,
  ⟨1420,1425,0,.geometry,3416280710,1233781⟩,
  ⟨1425,1429,0,.geometry,3341437804,1142856⟩,
  ⟨1429,1433,0,.geometry,3338235765,1080670⟩,
  ⟨1433,1439,0,.geometry,3452954293,1057758⟩,
  ⟨1439,1443,0,.geometry,3469206173,1005491⟩,
  ⟨1443,1476,0,.geometry,3430954754,940088⟩,
  ⟨1476,1480,0,.geometry,3427346951,887920⟩,
  ⟨1480,1485,0,.geometry,3396977430,831530⟩,
  ⟨1485,1490,0,.geometry,3431757936,794229⟩,
  ⟨1490,1495,0,.geometry,3507935246,766415⟩,
  ⟨1495,1499,0,.geometry,3519736958,726073⟩,
  ⟨1499,1539,0,.geometry,3464386084,674333⟩,
  ⟨1539,1544,0,.geometry,3550884499,652337⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 492560 225653 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 225653 492560 54814095107 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1544,1549,20,.geometry,3558222781,618515⟩,
  ⟨1549,1554,20,.geometry,3559121344,585863⟩,
  ⟨1554,1600,20,.geometry,3534363638,550550⟩,
  ⟨1600,1605,20,.geometry,3594262127,529938⟩,
  ⟨1605,1610,20,.geometry,3566074397,497521⟩,
  ⟨1610,1615,20,.geometry,3571981257,471156⟩,
  ⟨1615,1666,20,.geometry,3611726730,450450⟩,
  ⟨1666,1671,20,.geometry,3636336193,428648⟩,
  ⟨1671,1676,20,.geometry,3614816073,402556⟩,
  ⟨1676,1729,20,.geometry,3676754421,386780⟩,
  ⟨1729,1734,20,.geometry,3670554486,364566⟩,
  ⟨1734,1736,20,.geometry,1411442198,134571⟩,
  ⟨1736,1739,20,.off,2288725449,0⟩,
  ⟨1739,1795,20,.off,3709304823,0⟩,
  ⟨1795,1800,20,.off,3724818958,0⟩,
  ⟨1800,1856,20,.off,3755197220,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1023986 492560 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 492560 1023986 54489123209 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1856,1861,20,.off,3755082742,0⟩,
  ⟨1861,1920,20,.off,3840831794,0⟩,
  ⟨1920,1925,20,.off,3885744724,0⟩,
  ⟨1925,1985,20,.off,3843544823,0⟩,
  ⟨1985,1991,20,.off,3928239277,0⟩,
  ⟨1991,2051,20,.off,3937016256,0⟩,
  ⟨2051,2058,20,.off,4009387785,0⟩,
  ⟨2058,2122,20,.off,4068322313,0⟩,
  ⟨2122,2180,20,.off,4038104575,0⟩,
  ⟨2180,2184,20,.off,4140466199,0⟩,
  ⟨2184,2244,20,.off,4178592961,0⟩,
  ⟨2244,2306,19,.off,4210853976,0⟩,
  ⟨2306,2369,19,.off,4283796402,0⟩,
  ⟨2369,2433,19,.off,4274217056,0⟩,
  ⟨2433,2497,19,.off,4302982247,0⟩,
  ⟨2497,2561,19,.off,4333731960,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2235223 1023986 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1023986 2235223 65030915090 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2561,2625,19,.off,4357171604,0⟩,
  ⟨2625,2689,19,.off,4417500887,0⟩,
  ⟨2689,2754,19,.off,4460299386,0⟩,
  ⟨2754,2819,19,.off,4502159605,0⟩,
  ⟨2819,2884,19,.off,4551326719,0⟩,
  ⟨2884,3009,19,.off,4563779992,0⟩,
  ⟨3009,3528,19,.off,2626948435,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 3079677 2235223 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2235223 3079677 29479186628 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M101_448 (atoms : Atoms) : Ideal.Paid params 101 448 141630194847 [] :=
  Ideal.Paid.append (o := params) (a := 101) (b := 210) (c := 448)
    (x := 75329593812) (y := 66300601035) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M53_448 (atoms : Atoms) : Ideal.Paid params 53 448 215078536346 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 101) (c := 448)
    (x := 73448341499) (y := 141630194847) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M101_448 atoms)

private theorem M448_2095 (atoms : Atoms) : Ideal.Paid params 448 2095 116175468607 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 964) (c := 2095)
    (x := 59499261613) (y := 56676206994) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2095_9948 (atoms : Atoms) : Ideal.Paid params 2095 9948 104640192007 [] :=
  Ideal.Paid.append (o := params) (a := 2095) (b := 4562) (c := 9948)
    (x := 52865339738) (y := 51774852269) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M448_9948 (atoms : Atoms) : Ideal.Paid params 448 9948 220815660614 [] :=
  Ideal.Paid.append (o := params) (a := 448) (b := 2095) (c := 9948)
    (x := 116175468607) (y := 104640192007) (xs := []) (ys := [])
    (by decide) (by decide) (M448_2095 atoms) (M2095_9948 atoms)

private theorem M53_9948 (atoms : Atoms) : Ideal.Paid params 53 9948 435894196960 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 448) (c := 9948)
    (x := 215078536346) (y := 220815660614) (xs := []) (ys := [])
    (by decide) (by decide) (M53_448 atoms) (M448_9948 atoms)

private theorem M9948_47365 (atoms : Atoms) : Ideal.Paid params 9948 47365 100945828994 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 21703) (c := 47365)
    (x := 50405261290) (y := 50540567704) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M47365_225653 (atoms : Atoms) : Ideal.Paid params 47365 225653 103989444515 [] :=
  Ideal.Paid.append (o := params) (a := 47365) (b := 103380) (c := 225653)
    (x := 51403158087) (y := 52586286428) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M9948_225653 (atoms : Atoms) : Ideal.Paid params 9948 225653 204935273509 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 47365) (c := 225653)
    (x := 100945828994) (y := 103989444515) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_47365 atoms) (M47365_225653 atoms)

private theorem M225653_1023986 (atoms : Atoms) : Ideal.Paid params 225653 1023986 109303218316 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 492560) (c := 1023986)
    (x := 54814095107) (y := 54489123209) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1023986_3079677 (atoms : Atoms) : Ideal.Paid params 1023986 3079677 94510101718 [] :=
  Ideal.Paid.append (o := params) (a := 1023986) (b := 2235223) (c := 3079677)
    (x := 65030915090) (y := 29479186628) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M225653_3079677 (atoms : Atoms) : Ideal.Paid params 225653 3079677 203813320034 [] :=
  Ideal.Paid.append (o := params) (a := 225653) (b := 1023986) (c := 3079677)
    (x := 109303218316) (y := 94510101718) (xs := []) (ys := [])
    (by decide) (by decide) (M225653_1023986 atoms) (M1023986_3079677 atoms)

private theorem M9948_3079677 (atoms : Atoms) : Ideal.Paid params 9948 3079677 408748593543 [] :=
  Ideal.Paid.append (o := params) (a := 9948) (b := 225653) (c := 3079677)
    (x := 204935273509) (y := 203813320034) (xs := []) (ys := [])
    (by decide) (by decide) (M9948_225653 atoms) (M225653_3079677 atoms)

private theorem M53_3079677 (atoms : Atoms) : Ideal.Paid params 53 3079677 844642790503 [] :=
  Ideal.Paid.append (o := params) (a := 53) (b := 9948) (c := 3079677)
    (x := 435894196960) (y := 408748593543) (xs := []) (ys := [])
    (by decide) (by decide) (M53_9948 atoms) (M9948_3079677 atoms)

private theorem budget : ticks 154707237911 ≤ params.sharpMainLo - ticks 844642790503 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 154707237911 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 844642790503) (amount := 154707237911)
    valid logRange (M53_3079677 atoms) budget

end Ideal.G613
