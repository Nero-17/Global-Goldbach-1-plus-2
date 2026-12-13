import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G543 and Blocks.VerifiedGroups.V543. -/
namespace Ideal.G543

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨32000000000000000,33536000000000000,43,1080924⟩
def heads : Array DesignQuote := #[
  ⟨1,4,2862999843773936488,955301622844122435,7358118344646039327227670⟩,
  ⟨1,5,5546676403275403212,1513187741171726744,6835114834855021826027664⟩,
  ⟨2,5,7139080244782616724,1711268655094786251,6708872608353741739531111⟩,
  ⟨2,6,13009537553063363755,2688666329254693014,6313238487800622897028520⟩,
  ⟨2,7,20981185550584142920,3944850352994602042,5995378596074185536385413⟩,
  ⟨2,8,31405088048104308070,5503113468997496814,5759904053460596543878044⟩,
  ⟨2,9,44635795079869076838,7380508529245965237,5590697896673920231283696⟩,
  ⟨2,10,60442882316514165360,9560891597343458759,5444365824202051463118790⟩,
  ⟨2,11,79294580391329967644,12065606654282815577,5331439732368442733921599⟩,
  ⟨2,12,101118803052954247944,14888758502608353203,5236569226137906310849299⟩,
  ⟨3,12,167256513446896438212,21406103001017672877,5082483721620837105811523⟩,
  ⟨4,12,287216056887410911200,31818543260574812104,5035360552704831071102272⟩,
  ⟨5,12,481883574079044762582,46807950121530163920,5014491055344587254198123⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨23,24,12,.progression 9,12004639006,311132468⟩,
  ⟨24,25,13,.geometry,0,0⟩,
  ⟨25,27,12,.progression 9,10966886911,263662226⟩,
  ⟨27,28,13,.geometry,0,0⟩,
  ⟨28,29,13,.geometry,0,0⟩,
  ⟨29,31,12,.progression 8,9709667961,210867034⟩,
  ⟨31,32,13,.geometry,0,0⟩,
  ⟨32,33,13,.geometry,0,0⟩,
  ⟨33,35,12,.progression 7,8712620313,172873274⟩,
  ⟨35,66,12,.progression 7,8426922332,162715741⟩,
  ⟨66,67,13,.geometry,0,0⟩,
  ⟨67,70,12,.progression 6,7667034227,137138798⟩,
  ⟨70,72,12,.progression 6,7231415166,123199825⟩,
  ⟨72,75,12,.progression 6,7033910656,117182013⟩,
  ⟨75,76,13,.geometry,0,0⟩,
  ⟨76,79,12,.progression 5,6498273494,101439296⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 81 43 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 43 81 79851580741 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨79,80,11,.progression 5,6185145751,92680440⟩,
  ⟨80,81,13,.geometry,0,0⟩,
  ⟨81,82,11,.progression 5,5764847670,81596936⟩,
  ⟨82,83,13,.geometry,0,0⟩,
  ⟨83,84,11,.progression 5,5288298047,70004808⟩,
  ⟨84,85,11,.progression 4,10060479739,127950800⟩,
  ⟨85,86,11,.progression 4,9502143892,115420461⟩,
  ⟨86,87,11,.progression 4,4540923241,53228298⟩,
  ⟨87,88,13,.geometry,0,0⟩,
  ⟨88,89,13,.geometry,0,0⟩,
  ⟨89,90,11,.progression 3,7958744386,84359568⟩,
  ⟨90,91,11,.progression 3,3747552289,37843331⟩,
  ⟨91,92,11,.progression 3,3693124903,36857467⟩,
  ⟨92,93,11,.progression 3,6849555211,64506448⟩,
  ⟨93,94,11,.progression 3,3273183626,29804337⟩,
  ⟨94,95,11,.progression 2,3154037297,27882066⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 166 81 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 81 166 70840171012 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨95,96,11,.progression 2,6051462267,51695035⟩,
  ⟨96,97,11,.progression 2,5717492187,46640976⟩,
  ⟨97,98,13,.geometry,0,0⟩,
  ⟨98,99,11,.progression 1,10568261451,80949448⟩,
  ⟨99,128,13,.geometry,0,0⟩,
  ⟨128,129,11,.progression 1,2443884395,17604329⟩,
  ⟨129,130,11,.progression 1,6844681700,46838031⟩,
  ⟨130,131,11,.progression 1,6523590976,43120197⟩,
  ⟨131,132,11,.progression 0,2060974618,13076496⟩,
  ⟨132,133,11,.progression 0,3982751540,24576444⟩,
  ⟨133,134,10,.progression 0,5708255535,33984006⟩,
  ⟨134,135,10,.progression 0,3676160128,21314521⟩,
  ⟨135,136,10,.progression 0,1769657718,9973598⟩,
  ⟨136,137,10,.progression 0,6656104156,35904784⟩,
  ⟨137,138,10,.progression 0,1569973674,8139010⟩,
  ⟨138,139,10,.progression 0,4530706214,22901150⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 353 166 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 166 353 68560674584 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨139,140,10,.progression 16,4341058034,21242810⟩,
  ⟨140,141,10,.progression 16,4131089640,19440056⟩,
  ⟨141,142,10,.progression 16,3953815589,17989656⟩,
  ⟨142,143,10,.progression 16,3761874467,16494242⟩,
  ⟨143,144,10,.progression 16,4789468547,20314728⟩,
  ⟨144,145,10,.progression 16,5695718492,23341843⟩,
  ⟨145,146,10,.progression 16,3237140802,12801370⟩,
  ⟨146,147,10,.progression 16,3124942925,12088470⟩,
  ⟨147,148,10,.progression 16,2983280824,11225476⟩,
  ⟨148,149,10,.progression 16,2841142469,10402859⟩,
  ⟨149,150,10,.progression 16,4547422711,16301216⟩,
  ⟨150,151,10,.progression 16,5198045307,18200342⟩,
  ⟨151,152,10,.progression 16,4113187673,14079159⟩,
  ⟨152,153,10,.progression 15,3950341040,13250777⟩,
  ⟨153,154,10,.progression 15,3012337212,9786964⟩,
  ⟨154,155,10,.progression 15,4304644569,13563530⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 759 353 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 353 759 64236033799 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨155,156,10,.progression 15,2760215985,8496277⟩,
  ⟨156,157,10,.progression 15,4581291975,13688635⟩,
  ⟨157,158,10,.progression 15,3135908018,9164159⟩,
  ⟨158,159,10,.progression 15,3615620634,10363178⟩,
  ⟨159,160,10,.progression 15,3445583736,9667948⟩,
  ⟨160,161,10,.progression 15,3837876226,10573649⟩,
  ⟨161,162,10,.progression 15,4709498211,12767047⟩,
  ⟨162,163,10,.progression 15,3992708710,10673817⟩,
  ⟨163,192,10,.progression 15,2871067035,7596495⟩,
  ⟨192,193,10,.progression 15,3653127724,9578836⟩,
  ⟨193,194,10,.progression 15,3498857211,9119163⟩,
  ⟨194,195,10,.progression 14,3795100193,9840799⟩,
  ⟨195,196,9,.progression 14,2402162789,6090087⟩,
  ⟨196,197,9,.progression 14,5337786460,13303626⟩,
  ⟨197,198,9,.progression 14,3275325109,8050612⟩,
  ⟨198,199,9,.progression 14,4527682371,11008387⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1643 759 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 759 1643 59599795102 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨199,200,9,.progression 14,3314231005,7980838⟩,
  ⟨200,201,9,.progression 14,3179312932,7611510⟩,
  ⟨201,202,9,.progression 14,3339488647,7962772⟩,
  ⟨202,256,9,.progression 14,3196972520,7612135⟩,
  ⟨256,257,9,.progression 14,4170430118,9939425⟩,
  ⟨257,258,9,.progression 14,2936111793,7018793⟩,
  ⟨258,260,8,.progression 14,3813246026,9177858⟩,
  ⟨260,261,8,.progression 14,4129875611,10031829⟩,
  ⟨261,262,8,.progression 14,3021287243,7422608⟩,
  ⟨262,264,8,.progression 14,3107487210,7743376⟩,
  ⟨264,265,8,.progression 14,4891626242,12377474⟩,
  ⟨265,266,8,.progression 14,3045058965,7852940⟩,
  ⟨266,267,7,.progression 14,3493899172,9200803⟩,
  ⟨267,269,7,.progression 14,2780811765,7498274⟩,
  ⟨269,270,7,.progression 14,3735119452,10306623⟩,
  ⟨270,271,7,.progression 14,3732378598,10594094⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3577 1643 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1643 3577 56027668651 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨271,273,7,.progression 14,3580722403,10435602⟩,
  ⟨273,274,7,.progression 14,3729601898,11213435⟩,
  ⟨274,275,7,.progression 14,3420074672,10609175⟩,
  ⟨275,277,7,.progression 14,3420736985,10949623⟩,
  ⟨277,278,6,.progression 14,3404763551,11290283⟩,
  ⟨278,279,6,.progression 14,3388101665,11641915⟩,
  ⟨279,281,6,.progression 14,3731663651,13328872⟩,
  ⟨281,282,6,.progression 14,3100833433,11482406⟩,
  ⟨282,283,6,.progression 14,3648433190,14055556⟩,
  ⟨283,284,6,.progression 14,3387470540,13558595⟩,
  ⟨284,286,5,.progression 14,3456306559,14384746⟩,
  ⟨286,287,5,.progression 14,3799209198,16516788⟩,
  ⟨287,288,5,.progression 14,3246572649,14747463⟩,
  ⟨288,290,5,.progression 14,3657991458,17327040⟩,
  ⟨290,291,5,.progression 14,2890710923,14284034⟩,
  ⟨291,320,5,.progression 14,3857040675,19906404⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7797 3577 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3577 7797 55935965387 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨320,322,5,.progression 14,3207171924,17314600⟩,
  ⟨322,323,5,.progression 14,3230276760,18192689⟩,
  ⟨323,325,5,.progression 14,3829879785,22549318⟩,
  ⟨325,326,5,.progression 14,3730036082,23019185⟩,
  ⟨326,327,4,.progression 14,3505810128,22625719⟩,
  ⟨327,328,4,.progression 14,3291967074,22236876⟩,
  ⟨328,330,4,.progression 13,3338369595,23544016⟩,
  ⟨330,331,4,.progression 13,3370770210,24857317⟩,
  ⟨331,332,4,.progression 13,3281529725,25310512⟩,
  ⟨332,334,4,.progression 13,3741125863,30142540⟩,
  ⟨334,335,4,.progression 13,3480634409,29310581⟩,
  ⟨335,336,4,.geometry,3384374738,27052973⟩,
  ⟨336,340,4,.geometry,3289603173,24871437⟩,
  ⟨340,341,4,.geometry,3750804305,26860465⟩,
  ⟨341,345,4,.geometry,3596946621,24365992⟩,
  ⟨345,349,3,.geometry,3229797392,20719849⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 17007 7797 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7797 17007 55642071853 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨349,352,3,.geometry,3496029042,21277762⟩,
  ⟨352,384,3,.geometry,3542226134,20446499⟩,
  ⟨384,389,3,.geometry,3238077002,17659759⟩,
  ⟨389,394,3,.geometry,3566407570,18461962⟩,
  ⟨394,398,3,.geometry,3614978051,17684608⟩,
  ⟨398,402,3,.geometry,3626838687,16794686⟩,
  ⟨402,407,3,.geometry,3567882910,15619616⟩,
  ⟨407,411,3,.geometry,3307014068,13719180⟩,
  ⟨411,418,2,.geometry,3536270945,13880702⟩,
  ⟨418,452,2,.geometry,3360109722,12521681⟩,
  ⟨452,458,2,.geometry,3710121191,13095303⟩,
  ⟨458,463,2,.geometry,3350456411,11202758⟩,
  ⟨463,470,2,.geometry,3424561630,10852813⟩,
  ⟨470,475,2,.geometry,3850450144,11547775⟩,
  ⟨475,482,1,.geometry,3468756843,9850007⟩,
  ⟨482,516,1,.geometry,3529215473,9489007⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 37114 17007 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 17007 37114 56423499941 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨516,522,1,.geometry,3442115166,8773306⟩,
  ⟨522,528,1,.geometry,3471842707,8383831⟩,
  ⟨528,533,1,.geometry,3822627407,8731139⟩,
  ⟨533,540,1,.geometry,3362504105,7268531⟩,
  ⟨540,546,1,.geometry,3445488975,7050943⟩,
  ⟨546,581,1,.geometry,3613037219,6993139⟩,
  ⟨581,589,1,.geometry,3621965950,6629145⟩,
  ⟨589,596,1,.geometry,3549803998,6140173⟩,
  ⟨596,604,1,.geometry,3694642546,6038266⟩,
  ⟨604,611,1,.geometry,3646839869,5635628⟩,
  ⟨611,647,0,.geometry,3503807134,5123907⟩,
  ⟨647,654,0,.geometry,3571637671,4949733⟩,
  ⟨654,662,0,.geometry,3520002096,4622934⟩,
  ⟨662,674,0,.geometry,3743753646,4653728⟩,
  ⟨674,716,0,.geometry,3609233442,4245137⟩,
  ⟨716,728,0,.geometry,3704543524,4121474⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 81003 37114 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 37114 81003 57423206469 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨728,769,0,.geometry,3645588458,3838126⟩,
  ⟨769,782,0,.geometry,3603609174,3585863⟩,
  ⟨782,795,0,.geometry,3768861296,3545470⟩,
  ⟨795,837,0,.geometry,3663882747,3258525⟩,
  ⟨837,852,0,.geometry,3691631608,3101428⟩,
  ⟨852,866,0,.geometry,3711775242,2943581⟩,
  ⟨866,910,0,.geometry,3710726186,2777678⟩,
  ⟨910,924,0,.geometry,3713387611,2622903⟩,
  ⟨924,968,16,.geometry,3848576243,2567750⟩,
  ⟨968,981,16,.geometry,3777292955,2385991⟩,
  ⟨981,1024,16,.geometry,3835262957,2293116⟩,
  ⟨1024,1037,16,.geometry,3715917544,2104096⟩,
  ⟨1037,1051,16,.geometry,3909853618,2093897⟩,
  ⟨1051,1097,16,.geometry,3755430313,1902819⟩,
  ⟨1097,1155,16,.geometry,3740375363,1792650⟩,
  ⟨1155,1182,16,.geometry,3878824659,1756399⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 176807 81003 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 81003 176807 60013566266 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1182,1238,16,.geometry,3855110613,1649852⟩,
  ⟨1238,1291,16,.geometry,3895378354,1575654⟩,
  ⟨1291,1345,16,.geometry,3843340889,1467926⟩,
  ⟨1345,1372,16,.geometry,3978136912,1434258⟩,
  ⟨1372,1377,16,.geometry,3907663172,1328651⟩,
  ⟨1377,1410,16,.geometry,3902473809,1252669⟩,
  ⟨1410,1415,16,.geometry,4018629303,1215414⟩,
  ⟨1415,1420,16,.geometry,3940858160,1123889⟩,
  ⟨1420,1425,16,.geometry,4071677524,1093794⟩,
  ⟨1425,1429,16,.geometry,4004398980,1013186⟩,
  ⟨1429,1433,16,.geometry,4023491308,958056⟩,
  ⟨1433,1439,16,.geometry,4186408808,937744⟩,
  ⟨1439,1440,16,.geometry,1371347034,294710⟩,
  ⟨1440,1443,16,.off,2859628939,0⟩,
  ⟨1443,1476,16,.off,4211767777,0⟩,
  ⟨1476,1480,16,.off,4234745715,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 367559 176807 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 176807 367559 60320403100 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1480,1485,16,.off,4225585687,0⟩,
  ⟨1485,1490,16,.off,4298053820,0⟩,
  ⟨1490,1495,16,.off,4425037748,0⟩,
  ⟨1495,1499,15,.off,4471363572,0⟩,
  ⟨1499,1539,15,.off,4402354743,0⟩,
  ⟨1539,1544,15,.off,4513657239,0⟩,
  ⟨1544,1549,15,.off,4540353295,0⟩,
  ⟨1549,1554,15,.off,4563545047,0⟩,
  ⟨1554,1600,15,.off,4554773614,0⟩,
  ⟨1600,1605,15,.off,4656052724,0⟩,
  ⟨1605,1610,15,.off,4644385419,0⟩,
  ⟨1610,1615,15,.off,4678202209,0⟩,
  ⟨1615,1666,15,.off,4757493198,0⟩,
  ⟨1666,1671,15,.off,4818405852,0⟩,
  ⟨1671,1676,15,.off,4819339051,0⟩,
  ⟨1676,1729,15,.off,4932826162,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 802322 367559 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 367559 802322 73301429380 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1729,1734,15,.off,4956540095,0⟩,
  ⟨1734,1739,15,.off,5031181344,0⟩,
  ⟨1739,1795,15,.off,5077038500,0⟩,
  ⟨1795,1800,15,.off,5134265511,0⟩,
  ⟨1800,1856,15,.off,5213697791,0⟩,
  ⟨1856,1861,15,.off,5251965713,0⟩,
  ⟨1861,3522,15,.off,598333422,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1080924 802322 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 802322 1080924 31263022376 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M81_353 (atoms : Atoms) : Ideal.Paid params 81 353 139400845596 [] :=
  Ideal.Paid.append (o := params) (a := 81) (b := 166) (c := 353)
    (x := 70840171012) (y := 68560674584) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M43_353 (atoms : Atoms) : Ideal.Paid params 43 353 219252426337 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 81) (c := 353)
    (x := 79851580741) (y := 139400845596) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M81_353 atoms)

private theorem M353_1643 (atoms : Atoms) : Ideal.Paid params 353 1643 123835828901 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 759) (c := 1643)
    (x := 64236033799) (y := 59599795102) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1643_7797 (atoms : Atoms) : Ideal.Paid params 1643 7797 111963634038 [] :=
  Ideal.Paid.append (o := params) (a := 1643) (b := 3577) (c := 7797)
    (x := 56027668651) (y := 55935965387) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M353_7797 (atoms : Atoms) : Ideal.Paid params 353 7797 235799462939 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 1643) (c := 7797)
    (x := 123835828901) (y := 111963634038) (xs := []) (ys := [])
    (by decide) (by decide) (M353_1643 atoms) (M1643_7797 atoms)

private theorem M43_7797 (atoms : Atoms) : Ideal.Paid params 43 7797 455051889276 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 353) (c := 7797)
    (x := 219252426337) (y := 235799462939) (xs := []) (ys := [])
    (by decide) (by decide) (M43_353 atoms) (M353_7797 atoms)

private theorem M17007_81003 (atoms : Atoms) : Ideal.Paid params 17007 81003 113846706410 [] :=
  Ideal.Paid.append (o := params) (a := 17007) (b := 37114) (c := 81003)
    (x := 56423499941) (y := 57423206469) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7797_81003 (atoms : Atoms) : Ideal.Paid params 7797 81003 169488778263 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 17007) (c := 81003)
    (x := 55642071853) (y := 113846706410) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M17007_81003 atoms)

private theorem M81003_367559 (atoms : Atoms) : Ideal.Paid params 81003 367559 120333969366 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 176807) (c := 367559)
    (x := 60013566266) (y := 60320403100) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M367559_1080924 (atoms : Atoms) : Ideal.Paid params 367559 1080924 104564451756 [] :=
  Ideal.Paid.append (o := params) (a := 367559) (b := 802322) (c := 1080924)
    (x := 73301429380) (y := 31263022376) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M81003_1080924 (atoms : Atoms) : Ideal.Paid params 81003 1080924 224898421122 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 367559) (c := 1080924)
    (x := 120333969366) (y := 104564451756) (xs := []) (ys := [])
    (by decide) (by decide) (M81003_367559 atoms) (M367559_1080924 atoms)

private theorem M7797_1080924 (atoms : Atoms) : Ideal.Paid params 7797 1080924 394387199385 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 81003) (c := 1080924)
    (x := 169488778263) (y := 224898421122) (xs := []) (ys := [])
    (by decide) (by decide) (M7797_81003 atoms) (M81003_1080924 atoms)

private theorem M43_1080924 (atoms : Atoms) : Ideal.Paid params 43 1080924 849439088661 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 7797) (c := 1080924)
    (x := 455051889276) (y := 394387199385) (xs := []) (ys := [])
    (by decide) (by decide) (M43_7797 atoms) (M7797_1080924 atoms)

private theorem budget : ticks 149986652359 ≤ params.sharpMainLo - ticks 849439088661 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 149986652359 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 849439088661) (amount := 149986652359)
    valid logRange (M43_1080924 atoms) budget

end Ideal.G543
