import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G300 and Blocks.VerifiedGroups.V300. -/
namespace Ideal.G300

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2076972715412251,2101896387997198,29,237032⟩
def heads : Array DesignQuote := #[
  ⟨1,4,9929652029384695553,3313238848271070609,6501587613648084504656028⟩,
  ⟨1,5,19237361768623462239,5248135551001551476,6039464964638784380550575⟩,
  ⟨2,5,24760242348119068267,5935132582532823334,5927918118326194695421673⟩,
  ⟨2,6,45120559927556248061,9325006384479455123,5578338269614418092919487⟩,
  ⟨2,7,72768371316444433078,13681785027481571592,5297479245863076207148501⟩,
  ⟨2,8,108921260731362993257,19086253907580141490,5089415404283262005503844⟩,
  ⟨3,8,164334187502665073146,24888737034513788003,5021796164791011683660958⟩,
  ⟨4,8,243181227107796397086,32102930546005150187,5005687363595301525533915⟩,
  ⟨5,8,329929310335293776323,39091979029182538303,5000933946849026396906262⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17906164617,650291703⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16715749419,571031012⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13938199805,406572708⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12549483131,335221933⟩,
  ⟨22,24,8,.progression 5,11954332782,306885648⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 5,10918339310,260833353⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86513105421 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9663141240,210253234⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8667678440,173145172⟩,
  ⟨35,66,7,.progression 4,8382429251,163292027⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 3,7623731278,138530582⟩,
  ⟨70,72,7,.progression 3,7188789351,124645569⟩,
  ⟨72,75,7,.progression 3,6991588010,118652331⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6456770671,103181642⟩,
  ⟨79,80,7,.progression 3,6144668706,94739240⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 2,5726850904,83463387⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68055551035 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 2,5253113778,71537879⟩,
  ⟨84,85,7,.progression 1,9993157563,130858140⟩,
  ⟨85,86,7,.progression 1,9438117501,118265158⟩,
  ⟨86,87,7,.progression 1,4510150650,54629412⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 0,7903830513,87236903⟩,
  ⟨90,91,7,.progression 0,3721464358,39159252⟩,
  ⟨91,92,7,.progression 0,3667358461,38145629⟩,
  ⟨92,93,6,.progression 0,6799869017,66824747⟩,
  ⟨93,94,6,.progression 0,3248716866,30895456⟩,
  ⟨94,95,6,.progression 0,3129865087,29002443⟩,
  ⟨95,96,6,.progression 0,6003749918,54089742⟩,
  ⟨96,97,6,.progression 0,5670599704,49230090⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10476586472,85783751⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80672238490 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2421444051,18689471⟩,
  ⟨129,130,6,.progression 12,6778526826,49815571⟩,
  ⟨130,131,6,.progression 12,6458198919,45926030⟩,
  ⟨131,132,6,.progression 12,2039445141,14004023⟩,
  ⟨132,133,6,.progression 12,3940018324,26486197⟩,
  ⟨133,134,6,.progression 12,5646083786,36950712⟩,
  ⟨134,135,6,.progression 12,3636283434,23340956⟩,
  ⟨135,136,6,.progression 12,1750550995,11012160⟩,
  ⟨136,137,6,.progression 12,6584817221,40212280⟩,
  ⟨137,138,6,.progression 12,1553297344,9249392⟩,
  ⟨138,139,6,.progression 12,4482862144,26295359⟩,
  ⟨139,140,6,.progression 11,4295528061,24572098⟩,
  ⟨140,141,6,.progression 11,4088124227,22678200⟩,
  ⟨141,142,6,.progression 11,3913017851,21155907⟩,
  ⟨142,143,6,.progression 11,3723426346,19587988⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61701601014 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4740978864,24360461⟩,
  ⟨144,145,6,.progression 11,5638679056,28304872⟩,
  ⟨145,146,6,.progression 11,3205132866,15725897⟩,
  ⟨146,147,6,.progression 11,3094316031,14982646⟩,
  ⟨147,148,6,.progression 11,2954399600,14084202⟩,
  ⟨148,149,6,.progression 11,2814015541,13229478⟩,
  ⟨149,150,6,.progression 11,4504532813,20973930⟩,
  ⟨150,151,6,.progression 11,5149782281,23760451⟩,
  ⟨151,152,6,.progression 11,4075678968,18678059⟩,
  ⟨152,153,6,.progression 11,3914856106,17884893⟩,
  ⟨153,154,6,.progression 10,2985791058,13461794⟩,
  ⟨154,155,5,.progression 10,4266074932,18900266⟩,
  ⟨155,156,5,.progression 10,2734314869,11969399⟩,
  ⟨156,157,5,.progression 10,4535533280,19586427⟩,
  ⟨157,158,5,.progression 10,3102984060,13284888⟩,
  ⟨158,159,5,.progression 10,3575850836,15214666⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61577323490 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3405509694,14419176⟩,
  ⟨160,161,5,.progression 10,3790793549,16017600⟩,
  ⟨161,162,5,.progression 10,4648550881,19653443⟩,
  ⟨162,163,5,.progression 10,3938173715,16706069⟩,
  ⟨163,192,5,.progression 10,2829933354,12068728⟩,
  ⟨192,193,5,.progression 10,3597948995,15474916⟩,
  ⟨193,194,5,.progression 10,3443379924,14962104⟩,
  ⟨194,195,5,.progression 10,3732411631,16386872⟩,
  ⟨195,196,5,.progression 10,2361058074,10548298⟩,
  ⟨196,197,5,.progression 10,5249721929,23896430⟩,
  ⟨197,198,5,.progression 10,3223305559,14970760⟩,
  ⟨198,199,5,.progression 10,4458539661,21147597⟩,
  ⟨199,200,5,.progression 10,3266028276,15899016⟩,
  ⟨200,201,5,.progression 10,3135108562,15624888⟩,
  ⟨201,202,5,.progression 10,3295550566,16889184⟩,
  ⟨202,256,5,.progression 10,3157279954,16640072⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 57794599477 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4121951985,22386024⟩,
  ⟨257,258,5,.progression 10,2904221965,16234945⟩,
  ⟨258,260,5,.progression 10,3777579864,21883731⟩,
  ⟨260,261,5,.progression 10,4098793603,24572225⟩,
  ⟨261,262,5,.progression 10,3004205083,18643637⟩,
  ⟨262,264,5,.progression 10,3096259938,19938540⟩,
  ⟨264,265,4,.progression 10,4877422523,32577920⟩,
  ⟨265,266,4,.progression 10,3036850348,21142287⟩,
  ⟨266,267,4,.progression 10,3487895685,25276189⟩,
  ⟨267,269,4,.progression 10,2779664745,21001326⟩,
  ⟨269,270,4,.progression 10,3738192390,29343694⟩,
  ⟨270,271,4,.progression 10,3740968824,30693995⟩,
  ⟨271,273,4,.progression 10,3593843771,30670917⟩,
  ⟨273,274,4,.progression 10,3749219109,33451224⟩,
  ⟨274,275,4,.progression 10,3443525834,32067572⟩,
  ⟨275,277,4,.progression 10,3449698692,33487332⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 57313665917 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 10,3439874531,34926286⟩,
  ⟨278,279,3,.progression 10,3425201409,36381472⟩,
  ⟨279,281,3,.progression 10,3775164895,42065592⟩,
  ⟨281,282,3,.progression 10,3139066387,36536657⟩,
  ⟨282,283,3,.progression 9,3696174291,44962969⟩,
  ⟨283,284,3,.progression 9,3434332918,43568674⟩,
  ⟨284,286,3,.progression 9,3510463780,46411226⟩,
  ⟨286,287,3,.progression 9,3868041074,53507299⟩,
  ⟨287,288,3,.geometry,3313657859,47665791⟩,
  ⟨288,290,3,.geometry,3742767022,50990745⟩,
  ⟨290,291,2,.geometry,2958042739,38247985⟩,
  ⟨291,320,2,.geometry,3945928049,48376537⟩,
  ⟨320,322,2,.geometry,3280238235,38063275⟩,
  ⟨322,323,2,.geometry,3303046120,36398356⟩,
  ⟨323,325,2,.geometry,3915099794,40862216⟩,
  ⟨325,326,2,.geometry,3811908621,37556152⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 57235528956 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3582557808,33452617⟩,
  ⟨327,328,1,.geometry,3366474126,29808049⟩,
  ⟨328,330,1,.geometry,3416505908,28683532⟩,
  ⟨330,331,1,.geometry,3452481281,27426308⟩,
  ⟨331,332,1,.geometry,3363949426,25276386⟩,
  ⟨332,334,1,.geometry,3838401952,27320297⟩,
  ⟨334,335,1,.geometry,3574386556,24079293⟩,
  ⟨335,336,1,.geometry,3478859907,22163870⟩,
  ⟨336,340,1,.geometry,3384849011,20376588⟩,
  ⟨340,341,1,.geometry,3863329078,22006154⟩,
  ⟨341,345,1,.geometry,3708849526,19962490⟩,
  ⟨345,349,0,.geometry,3340181851,16975290⟩,
  ⟨349,352,0,.geometry,3616404240,17432376⟩,
  ⟨352,384,0,.geometry,3665143227,16751342⟩,
  ⟨384,389,0,.geometry,3351415221,14468231⟩,
  ⟨389,394,0,.geometry,3692269945,15125457⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 57057367343 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3743739125,14488590⟩,
  ⟨398,402,0,.geometry,3757227541,13759499⟩,
  ⟨402,407,0,.geometry,3697417029,12796791⟩,
  ⟨407,411,0,.geometry,3428247400,11239809⟩,
  ⟨411,418,0,.geometry,3672749328,11372141⟩,
  ⟨418,452,0,.geometry,3501015731,10258726⟩,
  ⟨452,458,0,.geometry,3879177558,10728682⟩,
  ⟨458,463,0,.geometry,3515731059,9178164⟩,
  ⟨463,470,0,.geometry,3606744938,8891463⟩,
  ⟨470,475,0,.geometry,4071200358,9460830⟩,
  ⟨475,482,12,.geometry,3672624262,8069888⟩,
  ⟨482,516,12,.geometry,3738477565,7774130⟩,
  ⟨516,522,12,.geometry,3648043229,7187773⟩,
  ⟨522,528,12,.geometry,3681491571,6868686⟩,
  ⟨528,533,12,.geometry,4055752243,7153229⟩,
  ⟨533,540,12,.geometry,3569644896,5954948⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 59394467182 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3659939545,5776684⟩,
  ⟨546,581,12,.geometry,3840349163,5729327⟩,
  ⟨581,589,12,.geometry,3852378815,5431116⟩,
  ⟨589,596,12,.geometry,3778231987,5030512⟩,
  ⟨596,604,12,.geometry,3935210612,4947023⟩,
  ⟨604,611,12,.geometry,3887136206,4617152⟩,
  ⟨611,647,12,.geometry,3748755399,4197911⟩,
  ⟨647,654,12,.geometry,3837692991,4055216⟩,
  ⟨654,662,12,.geometry,3798929603,3787477⟩,
  ⟨662,674,12,.geometry,4059268720,3812708⟩,
  ⟨674,716,12,.geometry,3932353248,3477959⟩,
  ⟨716,728,12,.geometry,4056442180,3376646⟩,
  ⟨728,769,12,.geometry,4012327624,3144506⟩,
  ⟨769,782,12,.geometry,3987467524,2937834⟩,
  ⟨782,795,12,.geometry,4193274942,2904742⟩,
  ⟨795,837,12,.geometry,4099482996,2669655⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 62745138023 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,4154768915,2540951⟩,
  ⟨852,866,12,.geometry,4202857283,2411631⟩,
  ⟨866,910,12,.geometry,4227838793,2275712⟩,
  ⟨910,924,12,.geometry,4257939707,2148909⟩,
  ⟨924,968,11,.geometry,4434567834,2103726⟩,
  ⟨968,973,11,.geometry,1675476167,762475⟩,
  ⟨973,981,11,.off,2692836699,0⟩,
  ⟨981,1024,11,.off,4454265683,0⟩,
  ⟨1024,1037,11,.off,4333427245,0⟩,
  ⟨1037,1051,11,.off,4579418285,0⟩,
  ⟨1051,1097,11,.off,4418132137,0⟩,
  ⟨1097,1155,11,.off,4420662994,0⟩,
  ⟨1155,1182,11,.off,4606425086,0⟩,
  ⟨1182,1238,11,.off,4600834146,0⟩,
  ⟨1238,1291,11,.off,4672385248,0⟩,
  ⟨1291,1345,11,.off,4634253040,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 66378332666 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4822795829,0⟩,
  ⟨1372,1377,11,.off,4764055816,0⟩,
  ⟨1377,1410,11,.off,4784622026,0⟩,
  ⟨1410,1411,11,.off,31287174,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 237032 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 237032 14402760845 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148727789525 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68055551035) (y := 80672238490) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235240894946 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86513105421) (y := 148727789525) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 119371922967 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61577323490) (y := 57794599477) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 181073523981 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61701601014) (y := 119371922967) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 416314418927 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235240894946) (y := 181073523981) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 114292896299 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 57235528956) (y := 57057367343) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 171606562216 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 57313665917) (y := 114292896299) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 122139605205 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 59394467182) (y := 62745138023) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_237032 (atoms : Atoms) : Ideal.Paid params 98458 237032 80781093511 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 237032)
    (x := 66378332666) (y := 14402760845) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_237032 (atoms : Atoms) : Ideal.Paid params 20670 237032 202920698716 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 237032)
    (x := 122139605205) (y := 80781093511) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_237032 atoms)

private theorem M1996_237032 (atoms : Atoms) : Ideal.Paid params 1996 237032 374527260932 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 237032)
    (x := 171606562216) (y := 202920698716) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_237032 atoms)

private theorem M29_237032 (atoms : Atoms) : Ideal.Paid params 29 237032 790841679859 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 237032)
    (x := 416314418927) (y := 374527260932) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_237032 atoms)

private theorem budget : ticks 209074120227 ≤ params.sharpMainLo - ticks 790841679859 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 209074120227 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 790841679859) (amount := 209074120227)
    valid logRange (M29_237032 atoms) budget

end Ideal.G300
