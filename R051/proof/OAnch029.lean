import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G029 and Blocks.VerifiedGroups.V029. -/
namespace Ideal.G029

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨10007898771478,10508293710051,19,27042⟩
def heads : Array DesignQuote := #[
  ⟨1,4,128961014528070537437,43029843001284980441,5861283514087448711197408⟩,
  ⟨1,5,249844371440014911034,68158819557153505764,5444672676076331033195631⟩,
  ⟨1,6,428116484476455758832,101955881284540724653,5186086638690120060642804⟩,
  ⟨2,5,321571902100916314762,77081017974742779923,5344111439315026766091754⟩,
  ⟨2,6,585999958123952069486,121106137856470867686,5028959706250582143292996⟩,
  ⟨3,6,783126916464287903237,142409298318721207412,5003370462967571682467456⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3584,0,5,.progression 4,27914417283,1598392924⟩,
  ⟨0,1,6,.geometry,0,0⟩,
  ⟨1,2,6,.geometry,0,0⟩,
  ⟨2,3,6,.geometry,0,0⟩,
  ⟨3,4,5,.progression 4,22863528406,1126685035⟩,
  ⟨4,5,6,.geometry,0,0⟩,
  ⟨5,6,6,.geometry,0,0⟩,
  ⟨6,7,6,.geometry,0,0⟩,
  ⟨7,8,6,.geometry,0,0⟩,
  ⟨8,9,6,.geometry,0,0⟩,
  ⟨9,10,5,.progression 1,17993733718,740593129⟩,
  ⟨10,11,6,.geometry,0,0⟩,
  ⟨11,12,5,.progression 1,16803487301,656464227⟩,
  ⟨12,13,6,.geometry,0,0⟩,
  ⟨13,14,6,.geometry,0,0⟩,
  ⟨14,15,6,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 35 19 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 19 35 89697302023 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨15,16,6,.geometry,0,0⟩,
  ⟨16,17,6,.geometry,0,0⟩,
  ⟨17,18,5,.progression 1,14026558395,482283173⟩,
  ⟨18,19,6,.geometry,0,0⟩,
  ⟨19,20,6,.geometry,0,0⟩,
  ⟨20,22,5,.progression 0,12638305719,401853449⟩,
  ⟨22,24,5,.progression 0,12043391065,369426947⟩,
  ⟨24,25,6,.geometry,0,0⟩,
  ⟨25,27,5,.progression 0,11008845980,316776875⟩,
  ⟨27,28,6,.geometry,0,0⟩,
  ⟨28,29,6,.geometry,0,0⟩,
  ⟨29,31,5,.progression 0,9755634845,259410892⟩,
  ⟨31,32,6,.geometry,0,0⟩,
  ⟨32,33,6,.geometry,0,0⟩,
  ⟨33,35,5,.progression 9,8761882300,214759858⟩,
  ⟨35,66,5,.progression 9,8477163433,202796199⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 63 35 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 35 63 78959089130 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨66,67,6,.geometry,0,0⟩,
  ⟨67,70,5,.progression 9,7719902777,172802270⟩,
  ⟨70,72,5,.progression 9,7285823519,156883530⟩,
  ⟨72,75,5,.progression 9,7089042232,150022007⟩,
  ⟨75,76,6,.geometry,0,0⟩,
  ⟨76,79,5,.progression 9,6555382060,132329041⟩,
  ⟨79,80,5,.progression 9,6243993105,122692782⟩,
  ⟨80,81,6,.geometry,0,0⟩,
  ⟨81,82,4,.progression 9,5827090457,110529154⟩,
  ⟨82,83,6,.geometry,0,0⟩,
  ⟨83,84,4,.progression 9,5351943255,97855767⟩,
  ⟨84,85,4,.progression 8,10189355158,182196110⟩,
  ⟨85,86,4,.progression 8,9632776463,166217543⟩,
  ⟨86,87,4,.progression 8,4606924215,77402789⟩,
  ⟨87,88,6,.geometry,0,0⟩,
  ⟨88,89,6,.geometry,0,0⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 127 63 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 63 127 71871164234 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨89,90,4,.progression 8,8094617926,126983256⟩,
  ⟨90,91,4,.progression 8,3816332770,58308474⟩,
  ⟨91,92,4,.progression 8,3762116527,57133344⟩,
  ⟨92,93,4,.progression 8,6989600866,103317904⟩,
  ⟨93,94,4,.progression 8,3343817225,48760167⟩,
  ⟨94,95,4,.progression 8,3225167044,46587318⟩,
  ⟨95,96,4,.progression 8,6194820593,88695808⟩,
  ⟨96,97,4,.progression 8,5862316468,83158405⟩,
  ⟨97,98,6,.geometry,0,0⟩,
  ⟨98,99,4,.progression 8,10861946017,153071243⟩,
  ⟨99,128,6,.geometry,0,0⟩,
  ⟨128,129,4,.progression 7,2518281364,34523692⟩,
  ⟨129,130,4,.progression 7,7070392776,94862418⟩,
  ⟨130,131,4,.progression 7,6751043416,89469266⟩,
  ⟨131,132,4,.progression 7,2137432730,28022168⟩,
  ⟨132,133,4,.progression 7,4136487335,53953556⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 266 127 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 127 266 75831220076 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨133,134,4,.progression 7,5941771563,77128380⟩,
  ⟨134,135,4,.progression 7,3833913519,49657835⟩,
  ⟨135,136,4,.progression 7,1849645902,23936226⟩,
  ⟨136,137,4,.progression 7,6983039679,90581492⟩,
  ⟨137,138,4,.progression 7,1653295931,21573491⟩,
  ⟨138,139,4,.progression 7,4783763246,62800176⟩,
  ⟨139,140,4,.progression 7,4597438004,60871700⟩,
  ⟨140,141,4,.progression 7,4391215844,58862516⟩,
  ⟨141,142,4,.progression 7,4217170040,57269592⟩,
  ⟨142,143,4,.progression 7,4028793630,55653805⟩,
  ⟨143,144,4,.progression 7,5149657780,72426509⟩,
  ⟨144,145,4,.progression 7,6151602302,88403902⟩,
  ⟨145,146,4,.progression 7,3514252790,51824923⟩,
  ⟨146,147,4,.progression 7,3404341517,51123764⟩,
  ⟨147,148,4,.progression 7,3265618713,50296170⟩,
  ⟨148,149,4,.progression 7,3126503241,49534909⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 569 266 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 266 569 67813969091 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨149,150,2,.progression 7,5023256700,81633944⟩,
  ⟨150,151,3,.progression 7,5762673972,96799203⟩,
  ⟨151,152,3,.progression 7,4573941625,79789484⟩,
  ⟨152,153,3,.progression 7,4403869846,79205691⟩,
  ⟨153,154,3,.progression 7,3368645266,62894227⟩,
  ⟨154,155,3,.progression 7,4829770086,93753809⟩,
  ⟨155,156,1,.progression 7,3105329233,62243563⟩,
  ⟨156,157,1,.progression 7,5169261641,108439158⟩,
  ⟨157,158,1,.progression 7,3547185243,77246604⟩,
  ⟨158,159,1,.progression 7,4099798104,92521151⟩,
  ⟨159,160,1,.progression 7,3919036841,92384942⟩,
  ⟨160,161,1,.progression 7,4378838640,107710935⟩,
  ⟨161,162,1,.progression 7,5391028791,138486524⟩,
  ⟨162,163,1,.progression 7,4586565611,123179160⟩,
  ⟨163,192,1,.progression 7,3308894514,92483282⟩,
  ⟨192,193,1,.progression 7,4226262520,123519919⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1228 569 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 569 1228 71206650229 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨193,194,1,.progression 7,4062695693,123765785⟩,
  ⟨194,195,1,.progression 7,4420982719,139510665⟩,
  ⟨195,196,0,.progression 6,2812511088,93215448⟩,
  ⟨196,197,0,.progression 6,6265302122,217483621⟩,
  ⟨197,198,0,.progression 6,3854141172,139887166⟩,
  ⟨198,199,0,.progression 6,5341104932,202268597⟩,
  ⟨199,200,0,.progression 6,3921232241,155858710⟩,
  ⟨200,201,0,.geometry,3771400999,149249915⟩,
  ⟨201,202,0,.geometry,3973414076,148616413⟩,
  ⟨202,256,0,.geometry,3815270498,135223704⟩,
  ⟨256,257,0,.geometry,4992919224,167447455⟩,
  ⟨257,258,0,.geometry,3525986839,112332272⟩,
  ⟨258,260,0,.geometry,4599402511,137819643⟩,
  ⟨260,261,0,.geometry,5004279297,141609189⟩,
  ⟨261,262,0,.geometry,3678212081,98371411⟩,
  ⟨262,264,0,.geometry,3802505826,95846184⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 2671 1228 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1228 2671 70099867496 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨264,265,0,.geometry,6015428437,143413363⟩,
  ⟨265,266,9,.geometry,3756331716,84435722⟩,
  ⟨266,267,9,.geometry,4317595687,91931224⟩,
  ⟨267,269,9,.geometry,3443771059,69347230⟩,
  ⟨269,270,9,.geometry,4634983881,88716086⟩,
  ⟨270,271,9,.geometry,4642848223,83822192⟩,
  ⟨271,273,9,.geometry,4464182487,76525896⟩,
  ⟨273,274,9,.geometry,4661998774,75382697⟩,
  ⟨274,275,9,.geometry,4286320933,65516027⟩,
  ⟨275,277,9,.geometry,4298499340,62204867⟩,
  ⟨277,278,9,.geometry,4294916594,58637846⟩,
  ⟨278,279,9,.geometry,4292087397,55373155⟩,
  ⟨279,281,9,.geometry,4749539023,57683822⟩,
  ⟨281,282,9,.geometry,3964200121,45557045⟩,
  ⟨282,283,9,.geometry,4687480640,50740363⟩,
  ⟨283,284,9,.geometry,4373557892,44712017⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 5821 2671 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 2671 5821 72037741756 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨284,286,9,.geometry,4489413521,43381139⟩,
  ⟨286,287,9,.geometry,4970437279,45138818⟩,
  ⟨287,288,9,.geometry,4279124075,36518496⟩,
  ⟨288,290,9,.geometry,4856659430,39065898⟩,
  ⟨290,291,9,.geometry,3867081123,29303225⟩,
  ⟨291,320,9,.geometry,5201248673,37063130⟩,
  ⟨320,322,9,.geometry,4361940498,29161778⟩,
  ⟨322,323,9,.geometry,4429771422,27886252⟩,
  ⟨323,325,9,.geometry,5299128153,31306241⟩,
  ⟨325,326,9,.geometry,5211587417,28773376⟩,
  ⟨326,327,9,.geometry,4948327650,25629527⟩,
  ⟨327,328,8,.geometry,4685045202,22837305⟩,
  ⟨328,330,8,.geometry,4772735373,21975807⟩,
  ⟨330,331,8,.geometry,4842693804,21012638⟩,
  ⟨331,332,8,.geometry,4738579149,19365529⟩,
  ⟨332,334,8,.geometry,5430030107,20931531⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 12694 5821 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 5821 12694 76863153566 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨334,335,8,.geometry,5079185726,18448483⟩,
  ⟨335,336,8,.geometry,4966593721,16981030⟩,
  ⟨336,340,8,.geometry,4856060170,15611749⟩,
  ⟨340,341,8,.geometry,5569761183,16860328⟩,
  ⟨341,345,8,.geometry,5374735964,15294617⟩,
  ⟨345,349,8,.geometry,4869872298,13005988⟩,
  ⟨349,352,8,.geometry,5319012171,13356267⟩,
  ⟨352,384,8,.geometry,5439842146,12834553⟩,
  ⟨384,389,8,.geometry,5024205570,11085357⟩,
  ⟨389,394,8,.geometry,5587707245,11588998⟩,
  ⟨394,398,8,.geometry,5725435013,11101130⟩,
  ⟨398,399,8,.geometry,1102668394,2055133⟩,
  ⟨399,402,8,.off,4703114668,0⟩,
  ⟨402,407,8,.off,5777005888,0⟩,
  ⟨407,411,8,.off,5414263052,0⟩,
  ⟨411,418,8,.off,5867968671,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 26379 12694 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 12694 26379 80835655513 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨418,449,8,.off,3101093568,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 27042 26379 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 26379 27042 3101093568 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M19_63 (atoms : Atoms) : Ideal.Paid params 19 63 168656391153 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 35) (c := 63)
    (x := 89697302023) (y := 78959089130) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M127_569 (atoms : Atoms) : Ideal.Paid params 127 569 143645189167 [] :=
  Ideal.Paid.append (o := params) (a := 127) (b := 266) (c := 569)
    (x := 75831220076) (y := 67813969091) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M63_569 (atoms : Atoms) : Ideal.Paid params 63 569 215516353401 [] :=
  Ideal.Paid.append (o := params) (a := 63) (b := 127) (c := 569)
    (x := 71871164234) (y := 143645189167) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M127_569 atoms)

private theorem M19_569 (atoms : Atoms) : Ideal.Paid params 19 569 384172744554 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 63) (c := 569)
    (x := 168656391153) (y := 215516353401) (xs := []) (ys := [])
    (by decide) (by decide) (M19_63 atoms) (M63_569 atoms)

private theorem M1228_5821 (atoms : Atoms) : Ideal.Paid params 1228 5821 142137609252 [] :=
  Ideal.Paid.append (o := params) (a := 1228) (b := 2671) (c := 5821)
    (x := 70099867496) (y := 72037741756) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M569_5821 (atoms : Atoms) : Ideal.Paid params 569 5821 213344259481 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 1228) (c := 5821)
    (x := 71206650229) (y := 142137609252) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1228_5821 atoms)

private theorem M12694_27042 (atoms : Atoms) : Ideal.Paid params 12694 27042 83936749081 [] :=
  Ideal.Paid.append (o := params) (a := 12694) (b := 26379) (c := 27042)
    (x := 80835655513) (y := 3101093568) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M5821_27042 (atoms : Atoms) : Ideal.Paid params 5821 27042 160799902647 [] :=
  Ideal.Paid.append (o := params) (a := 5821) (b := 12694) (c := 27042)
    (x := 76863153566) (y := 83936749081) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M12694_27042 atoms)

private theorem M569_27042 (atoms : Atoms) : Ideal.Paid params 569 27042 374144162128 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 5821) (c := 27042)
    (x := 213344259481) (y := 160799902647) (xs := []) (ys := [])
    (by decide) (by decide) (M569_5821 atoms) (M5821_27042 atoms)

private theorem M19_27042 (atoms : Atoms) : Ideal.Paid params 19 27042 758316906682 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 569) (c := 27042)
    (x := 384172744554) (y := 374144162128) (xs := []) (ys := [])
    (by decide) (by decide) (M19_569 atoms) (M569_27042 atoms)

private theorem budget : ticks 241433958875 ≤ params.sharpMainLo - ticks 758316906682 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 241433958875 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 758316906682) (amount := 241433958875)
    valid logRange (M19_27042 atoms) budget

end Ideal.G029
