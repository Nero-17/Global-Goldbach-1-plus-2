import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G565 and Blocks.VerifiedGroups.V565. -/
namespace Ideal.G565

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨87305481439408019,91496144548499603,43,1337341⟩
def heads : Array DesignQuote := #[
  ⟨1,4,1733306997256254837,578355339772852490,7358118309142968247061795⟩,
  ⟨1,5,3358048766152528055,916108786228127238,6835114801875453347148089⟩,
  ⟨2,5,4322116218737931776,1036030234632471980,6708872575983294578203401⟩,
  ⟨2,6,7876187330012813405,1627762887874480015,6313238457339118436242818⟩,
  ⟨2,7,12702353688060555791,2388277389780514392,5995378567146361535864229⟩,
  ⟨2,8,19013155056843403269,3331675550487305810,5759904025668942013920323⟩,
  ⟨2,9,27023241816314985669,4468281447507800232,5590697869698688858745040⟩,
  ⟨2,10,36593111245659650049,5788321275797995683,5444365797932875324668199⟩,
  ⟨2,11,48006237827858058531,7304717033064194070,5331439706644137291671642⟩,
  ⟨2,12,61218979316929825567,9013899669651315267,5236569200871352996025350⟩,
  ⟨3,12,101259834408450749782,12959607393429881775,5082483697097749492823317⟩,
  ⟨4,12,173885311292230879910,19263470257445269745,5035360528409113709200739⟩,
  ⟨5,12,291740223170773897215,28338304101285522266,5014491031149565642688698⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨23,24,12,.progression 10,11978843210,301180795⟩,
  ⟨24,25,13,.geometry,0,0⟩,
  ⟨25,27,12,.progression 10,10940915605,255079893⟩,
  ⟨27,28,13,.geometry,0,0⟩,
  ⟨28,29,13,.geometry,0,0⟩,
  ⟨29,31,12,.progression 9,9683461279,203217104⟩,
  ⟨31,32,13,.geometry,0,0⟩,
  ⟨32,33,13,.geometry,0,0⟩,
  ⟨33,35,12,.progression 9,8686204448,166436263⟩,
  ⟨35,66,12,.progression 8,8400439787,156544367⟩,
  ⟨66,67,13,.geometry,0,0⟩,
  ⟨67,70,12,.progression 8,7640369846,131545686⟩,
  ⟨70,72,12,.progression 7,7204640066,118103515⟩,
  ⟨72,75,12,.progression 7,7007080513,112235173⟩,
  ⟨75,76,13,.geometry,0,0⟩,
  ⟨76,79,12,.progression 7,6471291067,97082555⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 81 43 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 43 81 79554671172 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨79,80,12,.progression 7,6158620506,88809451⟩,
  ⟨80,81,13,.geometry,0,0⟩,
  ⟨81,82,12,.progression 6,5740039713,78074399⟩,
  ⟨82,83,13,.geometry,0,0⟩,
  ⟨83,84,12,.progression 5,5265435333,66788885⟩,
  ⟨84,85,12,.progression 5,10016858585,121852941⟩,
  ⟨85,86,12,.progression 5,9460797552,109804138⟩,
  ⟨86,87,12,.progression 5,4521105401,50591953⟩,
  ⟨87,88,13,.geometry,0,0⟩,
  ⟨88,89,13,.geometry,0,0⟩,
  ⟨89,90,12,.progression 4,7923671899,79862223⟩,
  ⟨90,91,11,.progression 4,3730087077,35810982⟩,
  ⟨91,92,11,.progression 4,3675639740,34874253⟩,
  ⟨92,93,11,.progression 4,6814390904,60998587⟩,
  ⟨93,94,11,.progression 4,3255542714,28172179⟩,
  ⟨94,95,11,.progression 3,3136347939,26371305⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 166 81 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 81 166 70480548659 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨95,96,11,.progression 3,6015974958,48913773⟩,
  ⟨96,97,11,.progression 3,5681858508,44158163⟩,
  ⟨97,98,13,.geometry,0,0⟩,
  ⟨98,99,11,.progression 3,10496581688,76838227⟩,
  ⟨99,128,13,.geometry,0,0⟩,
  ⟨128,129,11,.progression 2,2425862710,16687245⟩,
  ⟨129,130,11,.progression 2,6790349443,44178130⟩,
  ⟨130,131,11,.progression 1,6469071339,40507758⟩,
  ⟨131,132,11,.progression 1,2042731654,12248557⟩,
  ⟨132,133,11,.progression 1,3946175291,23033033⟩,
  ⟨133,134,11,.progression 1,5654525761,31874448⟩,
  ⟨134,135,11,.progression 1,3641525622,20003904⟩,
  ⟨135,136,11,.progression 1,1752967250,9367106⟩,
  ⟨136,137,11,.progression 0,6593210532,33723777⟩,
  ⟨137,138,11,.progression 0,1555110659,7589273⟩,
  ⟨138,139,11,.progression 0,4487755389,21242940⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 353 166 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 166 353 67984067138 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨139,140,11,.progression 0,4299839773,19695837⟩,
  ⟨140,141,11,.progression 0,4091788274,18063381⟩,
  ⟨141,142,11,.progression 0,3916131366,16750162⟩,
  ⟨142,143,11,.progression 0,3725939834,15396373⟩,
  ⟨143,144,10,.progression 0,4742578116,19010023⟩,
  ⟨144,145,10,.progression 16,5636887246,21746594⟩,
  ⟨145,146,10,.progression 16,3201699790,11836755⟩,
  ⟨146,147,10,.progression 16,3089408507,11118966⟩,
  ⟨147,148,10,.progression 16,2947624058,10249554⟩,
  ⟨148,149,10,.progression 16,2805356712,9420169⟩,
  ⟨149,150,10,.progression 16,4487601191,14654037⟩,
  ⟨150,151,10,.progression 16,5126002126,16210217⟩,
  ⟨151,152,10,.progression 16,4052922854,12408705⟩,
  ⟨152,153,10,.progression 16,3889897054,11628326⟩,
  ⟨153,154,10,.progression 16,2963811743,8627002⟩,
  ⟨154,155,10,.progression 16,4231597547,12013371⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 759 353 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 353 759 63437915663 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨155,156,10,.progression 16,2711379104,7555798⟩,
  ⟨156,157,10,.progression 16,4495496522,12244083⟩,
  ⟨157,158,10,.progression 15,3074434658,8188785⟩,
  ⟨158,159,10,.progression 15,3541637131,9185939⟩,
  ⟨159,160,10,.progression 15,3371340112,8482507⟩,
  ⟨160,161,10,.progression 15,3750965804,9181400⟩,
  ⟨161,162,10,.progression 15,4597376126,10965023⟩,
  ⟨162,163,10,.progression 15,3892700625,9061167⟩,
  ⟨163,192,10,.progression 15,2795830671,6379745⟩,
  ⟨192,193,10,.progression 15,3552470253,7945702⟩,
  ⟨193,194,10,.progression 15,3397882750,7476030⟩,
  ⟨194,195,10,.progression 15,3681201317,7999575⟩,
  ⟨195,196,10,.progression 15,2326884697,4982626⟩,
  ⟨196,197,10,.progression 15,5169893094,10951381⟩,
  ⟨197,198,10,.progression 15,3171920443,6667071⟩,
  ⟨198,199,10,.progression 15,4384212173,9169365⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1643 759 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 759 1643 58052061677 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨199,200,10,.progression 14,3208750914,6630199⟩,
  ⟨200,201,10,.progression 14,3077735925,6252901⟩,
  ⟨201,202,10,.progression 14,3232313961,6458534⟩,
  ⟨202,256,10,.progression 14,3093913622,6098628⟩,
  ⟨256,257,10,.progression 14,4035350713,7862657⟩,
  ⟨257,258,10,.progression 14,2840576150,5487098⟩,
  ⟨258,260,9,.progression 14,3687557586,7075043⟩,
  ⟨260,261,9,.progression 14,3990604630,7633774⟩,
  ⟨261,262,9,.progression 14,2917043498,5577666⟩,
  ⟨262,264,9,.progression 14,2997627073,5744020⟩,
  ⟨264,265,9,.progression 14,4714635768,9073655⟩,
  ⟨265,266,9,.progression 14,2931994765,5684595⟩,
  ⟨266,267,9,.progression 14,3363470598,6583180⟩,
  ⟨267,269,9,.progression 14,2677098827,5303607⟩,
  ⟨269,270,9,.progression 14,3595935140,7217209⟩,
  ⟨270,271,8,.progression 14,3593428475,7337318⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3577 1643 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1643 3577 54064057729 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨271,273,8,.progression 14,3444711351,7160968⟩,
  ⟨273,274,8,.progression 14,3584637548,7619275⟩,
  ⟨274,275,8,.progression 14,3284115670,7144738⟩,
  ⟨275,277,8,.progression 14,3281703717,7314365⟩,
  ⟨277,278,8,.progression 14,3266070953,7481302⟩,
  ⟨278,279,7,.progression 14,3250815511,7658214⟩,
  ⟨279,281,7,.progression 14,3577692519,8704974⟩,
  ⟨281,282,7,.progression 14,2970710889,7453497⟩,
  ⟨282,283,7,.progression 14,3492455146,9068419⟩,
  ⟨283,284,7,.progression 14,3240007375,8701137⟩,
  ⟨284,286,7,.progression 14,3306586494,9186639⟩,
  ⟨286,287,7,.progression 14,3636820873,10496769⟩,
  ⟨287,288,7,.progression 14,3109744648,9330629⟩,
  ⟨288,290,6,.progression 14,3505822875,10920405⟩,
  ⟨290,291,6,.progression 14,2768769260,8970576⟩,
  ⟨291,320,6,.progression 14,3691931503,12459927⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7797 3577 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3577 7797 53552268166 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨320,322,6,.progression 14,3067735715,10803767⟩,
  ⟨322,323,6,.progression 14,3087729137,11321325⟩,
  ⟨323,325,6,.progression 14,3658149450,13996569⟩,
  ⟨325,326,5,.progression 14,3559250120,14253132⟩,
  ⟨326,327,5,.progression 14,3340289469,13980290⟩,
  ⟨327,328,5,.progression 14,3135268244,13714120⟩,
  ⟨328,330,5,.progression 14,3178117899,14529847⟩,
  ⟨330,331,5,.progression 14,3207498160,15353124⟩,
  ⟨331,332,5,.progression 14,3121089223,15644695⟩,
  ⟨332,334,5,.progression 14,3556497944,18643419⟩,
  ⟨334,335,5,.progression 14,3307181269,18139343⟩,
  ⟨335,336,5,.progression 13,3214001501,18415920⟩,
  ⟨336,340,5,.progression 13,3122245384,18689396⟩,
  ⟨340,341,5,.progression 13,3557963836,22223293⟩,
  ⟨341,345,4,.progression 13,3405663718,22245100⟩,
  ⟨345,349,4,.progression 13,3057514073,20917345⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 17007 7797 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7797 17007 52839065827 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨349,352,4,.geometry,3309017127,21839003⟩,
  ⟨352,384,4,.geometry,3352183782,20985813⟩,
  ⟨384,389,4,.geometry,3063782449,18125568⟩,
  ⟨389,394,4,.geometry,3373840439,18948930⟩,
  ⟨394,398,4,.geometry,3419103941,18151073⟩,
  ⟨398,402,4,.geometry,3429629487,17237678⟩,
  ⟨402,407,4,.geometry,3373156889,16031612⟩,
  ⟨407,411,4,.geometry,3125860745,14081049⟩,
  ⟨411,418,3,.geometry,3344283945,14246832⟩,
  ⟨418,452,3,.geometry,3178387939,12851963⟩,
  ⟨452,458,3,.geometry,3510308779,13440716⟩,
  ⟨458,463,3,.geometry,3170796222,11498251⟩,
  ⟨463,470,3,.geometry,3241747099,11139076⟩,
  ⟨470,475,3,.geometry,3645880498,11852369⟩,
  ⟨475,482,3,.geometry,3285395918,10109819⟩,
  ⟨482,516,3,.geometry,3346586608,9739297⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 37114 17007 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 17007 37114 53410240916 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨516,522,3,.geometry,3267876382,9004718⟩,
  ⟨522,528,3,.geometry,3300196288,8604969⟩,
  ⟨528,533,2,.geometry,3629821266,8961438⟩,
  ⟨533,540,2,.geometry,3187815519,7460252⟩,
  ⟨540,546,2,.geometry,3261124131,7236925⟩,
  ⟨546,581,2,.geometry,3413790895,7177595⟩,
  ⟨581,589,2,.geometry,3416077360,6804000⟩,
  ⟨589,596,2,.geometry,3341731222,6302131⟩,
  ⟨596,604,1,.geometry,3470571305,6197535⟩,
  ⟨604,611,1,.geometry,3415909720,5784277⟩,
  ⟨611,647,1,.geometry,3281668020,5259059⟩,
  ⟨647,654,1,.geometry,3346442489,5080291⟩,
  ⟨654,662,1,.geometry,3299330542,4744872⟩,
  ⟨662,674,1,.geometry,3510481395,4776478⟩,
  ⟨674,716,1,.geometry,3385772202,4357110⟩,
  ⟨716,728,1,.geometry,3476704773,4230185⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 81003 37114 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 37114 81003 54107295344 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨728,769,1,.geometry,3422909715,3939363⟩,
  ⟨769,782,1,.geometry,3385092183,3680446⟩,
  ⟨782,795,1,.geometry,3542037288,3638987⟩,
  ⟨795,837,0,.geometry,3442985133,3344473⟩,
  ⟨837,852,0,.geometry,3459043492,3183233⟩,
  ⟨852,866,0,.geometry,3467417924,3021222⟩,
  ⟨866,910,0,.geometry,3455632424,2850944⟩,
  ⟨910,924,0,.geometry,3446939367,2692085⟩,
  ⟨924,968,0,.geometry,3564764448,2635477⟩,
  ⟨968,981,0,.geometry,3502193798,2448924⟩,
  ⟨981,1024,0,.geometry,3559588182,2353600⟩,
  ⟨1024,1037,0,.geometry,3452439852,2159594⟩,
  ⟨1037,1051,0,.geometry,3636655093,2149125⟩,
  ⟨1051,1097,0,.geometry,3496995153,1953007⟩,
  ⟨1097,1155,0,.geometry,3487075736,1839933⟩,
  ⟨1155,1182,0,.geometry,3620623032,1802726⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 176807 81003 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 81003 176807 55986085959 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1182,1238,0,.geometry,3603041687,1693368⟩,
  ⟨1238,1291,0,.geometry,3645407984,1617213⟩,
  ⟨1291,1345,16,.geometry,3592346534,1506642⟩,
  ⟨1345,1372,16,.geometry,3706813310,1472087⟩,
  ⟨1372,1377,16,.geometry,3629321044,1363694⟩,
  ⟨1377,1410,16,.geometry,3612596294,1285708⟩,
  ⟨1410,1415,16,.geometry,3707122273,1247470⟩,
  ⟨1415,1420,16,.geometry,3622486954,1153531⟩,
  ⟨1420,1425,16,.geometry,3728861770,1122642⟩,
  ⟨1425,1429,16,.geometry,3653275269,1039907⟩,
  ⟨1429,1433,16,.geometry,3656161818,983323⟩,
  ⟨1433,1439,16,.geometry,3788675426,962475⟩,
  ⟨1439,1443,16,.geometry,3813668100,914917⟩,
  ⟨1443,1476,16,.geometry,3779046289,855405⟩,
  ⟨1476,1480,16,.geometry,3782719778,807937⟩,
  ⟨1480,1485,16,.geometry,3757118979,756627⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 385936 176807 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 176807 385936 59097446455 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1485,1490,16,.geometry,3803742373,722686⟩,
  ⟨1490,1495,16,.geometry,3896998783,697378⟩,
  ⟨1495,1499,16,.geometry,3919194863,660670⟩,
  ⟨1499,1536,16,.geometry,685627629,111430⟩,
  ⟨1536,1539,16,.off,3180716723,0⟩,
  ⟨1539,1544,16,.off,3973160263,0⟩,
  ⟨1544,1549,16,.off,4005601954,0⟩,
  ⟨1549,1554,16,.off,4035287007,0⟩,
  ⟨1554,1600,16,.off,4037084992,0⟩,
  ⟨1600,1605,16,.off,4136806577,0⟩,
  ⟨1605,1610,16,.off,4136641620,0⟩,
  ⟨1610,1615,16,.off,4177414981,0⟩,
  ⟨1615,1666,16,.off,4259248548,0⟩,
  ⟨1666,1671,15,.off,4315184551,0⟩,
  ⟨1671,1676,15,.off,4296447097,0⟩,
  ⟨1676,1729,15,.off,4377207268,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 802322 385936 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 385936 802322 61238557393 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1729,1734,15,.off,4377232917,0⟩,
  ⟨1734,1739,15,.off,4421325199,0⟩,
  ⟨1739,1795,15,.off,4439223372,0⟩,
  ⟨1795,1800,15,.off,4466130048,0⟩,
  ⟨1800,1856,15,.off,4511262882,0⟩,
  ⟨1856,1861,15,.off,4520041435,0⟩,
  ⟨1861,1920,15,.off,4632700831,0⟩,
  ⟨1920,1925,15,.off,4696766280,0⟩,
  ⟨1925,1985,15,.off,4655750650,0⟩,
  ⟨1985,1991,15,.off,4768879595,0⟩,
  ⟨1991,3523,15,.off,2248722312,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1337341 802322 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 802322 1337341 47738035521 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M81_353 (atoms : Atoms) : Ideal.Paid params 81 353 138464615797 [] :=
  Ideal.Paid.append (o := params) (a := 81) (b := 166) (c := 353)
    (x := 70480548659) (y := 67984067138) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M43_353 (atoms : Atoms) : Ideal.Paid params 43 353 218019286969 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 81) (c := 353)
    (x := 79554671172) (y := 138464615797) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M81_353 atoms)

private theorem M353_1643 (atoms : Atoms) : Ideal.Paid params 353 1643 121489977340 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 759) (c := 1643)
    (x := 63437915663) (y := 58052061677) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1643_7797 (atoms : Atoms) : Ideal.Paid params 1643 7797 107616325895 [] :=
  Ideal.Paid.append (o := params) (a := 1643) (b := 3577) (c := 7797)
    (x := 54064057729) (y := 53552268166) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M353_7797 (atoms : Atoms) : Ideal.Paid params 353 7797 229106303235 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 1643) (c := 7797)
    (x := 121489977340) (y := 107616325895) (xs := []) (ys := [])
    (by decide) (by decide) (M353_1643 atoms) (M1643_7797 atoms)

private theorem M43_7797 (atoms : Atoms) : Ideal.Paid params 43 7797 447125590204 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 353) (c := 7797)
    (x := 218019286969) (y := 229106303235) (xs := []) (ys := [])
    (by decide) (by decide) (M43_353 atoms) (M353_7797 atoms)

private theorem M17007_81003 (atoms : Atoms) : Ideal.Paid params 17007 81003 107517536260 [] :=
  Ideal.Paid.append (o := params) (a := 17007) (b := 37114) (c := 81003)
    (x := 53410240916) (y := 54107295344) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7797_81003 (atoms : Atoms) : Ideal.Paid params 7797 81003 160356602087 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 17007) (c := 81003)
    (x := 52839065827) (y := 107517536260) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M17007_81003 atoms)

private theorem M81003_385936 (atoms : Atoms) : Ideal.Paid params 81003 385936 115083532414 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 176807) (c := 385936)
    (x := 55986085959) (y := 59097446455) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M385936_1337341 (atoms : Atoms) : Ideal.Paid params 385936 1337341 108976592914 [] :=
  Ideal.Paid.append (o := params) (a := 385936) (b := 802322) (c := 1337341)
    (x := 61238557393) (y := 47738035521) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M81003_1337341 (atoms : Atoms) : Ideal.Paid params 81003 1337341 224060125328 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 385936) (c := 1337341)
    (x := 115083532414) (y := 108976592914) (xs := []) (ys := [])
    (by decide) (by decide) (M81003_385936 atoms) (M385936_1337341 atoms)

private theorem M7797_1337341 (atoms : Atoms) : Ideal.Paid params 7797 1337341 384416727415 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 81003) (c := 1337341)
    (x := 160356602087) (y := 224060125328) (xs := []) (ys := [])
    (by decide) (by decide) (M7797_81003 atoms) (M81003_1337341 atoms)

private theorem M43_1337341 (atoms : Atoms) : Ideal.Paid params 43 1337341 831542317619 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 7797) (c := 1337341)
    (x := 447125590204) (y := 384416727415) (xs := []) (ys := [])
    (by decide) (by decide) (M43_7797 atoms) (M7797_1337341 atoms)

private theorem budget : ticks 168109989464 ≤ params.sharpMainLo - ticks 831542317619 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 168109989464 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 831542317619) (amount := 168109989464)
    valid logRange (M43_1337341 atoms) budget

end Ideal.G565
