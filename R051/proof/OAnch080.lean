import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G080 and Blocks.VerifiedGroups.V080. -/
namespace Ideal.G080

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨58027829760000,59942748142080,23,59833⟩
def heads : Array DesignQuote := #[
  ⟨1,4,56706226967745621570,18921109072401182730,6206062388164302566062863⟩,
  ⟨1,5,109860633042920147758,29970838123869065033,5764945208613408511122120⟩,
  ⟨1,6,188249787113112185347,44832102926798340445,5491148338547336339089935⟩,
  ⟨2,5,141400564605019788741,33894112708435189536,5658468648032158221998492⟩,
  ⟨2,6,257674056575939845853,53252865543829903560,5324778712639132762334267⟩,
  ⟨2,7,415564961043558376590,78133379048483427307,5056685944032770427219419⟩,
  ⟨3,7,597219333389994477662,97466266413252046100,5010894685092322014188573⟩,
  ⟨4,7,813759624552152029659,117558563995602820850,5001783967483063246890048⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22851942579,1088785320⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17983061813,715981075⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 4,16793013000,634288623⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,6,.progression 2,14013090487,463000681⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74543163578 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,6,.progression 3,12622251498,384029666⟩,
  ⟨22,24,6,.progression 1,12026212399,352475283⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,6,.progression 1,10989683640,300463737⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 1,9734012393,243734893⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 0,8738253960,202326216⟩,
  ⟨35,66,6,.progression 0,8452943893,190803179⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 0,7694099856,161903774⟩,
  ⟨70,72,6,.progression 0,7259097108,146557179⟩,
  ⟨72,75,6,.progression 0,7061885319,139938657⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86700672650 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 0,6527050280,122865047⟩,
  ⟨79,80,6,.progression 11,6214960326,112808431⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 11,5797189343,99703572⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5323542019,86008996⟩,
  ⟨84,85,6,.progression 11,10134159678,158232049⟩,
  ⟨85,86,6,.progression 11,9579308238,144080561⟩,
  ⟨86,87,6,.progression 11,4580834071,66984624⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,8045823274,109297431⟩,
  ⟨90,91,6,.progression 11,3792622535,50047600⟩,
  ⟨91,92,6,.progression 11,3738564172,49003798⟩,
  ⟨92,93,6,.progression 11,6944058132,88276980⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 71765421157 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 10,3321479618,41062688⟩,
  ⟨94,95,6,.progression 10,3203166111,38690260⟩,
  ⟨95,96,5,.progression 10,6149676176,72477211⟩,
  ⟨96,97,5,.progression 10,5814830075,66395891⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,5,.progression 10,10760783466,118155324⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,5,.progression 10,2491549815,26452831⟩,
  ⟨129,130,5,.progression 10,6986598411,72384949⟩,
  ⟨130,131,5,.progression 10,6664837053,68061696⟩,
  ⟨131,132,5,.progression 10,2107832285,21242014⟩,
  ⟨132,133,5,.progression 10,4076209573,40804262⟩,
  ⟨133,134,5,.progression 10,5849287720,58148839⟩,
  ⟨134,135,5,.progression 10,3771244171,37348060⟩,
  ⟨135,136,5,.progression 10,1817769392,17954533⟩,
  ⟨136,137,5,.progression 9,6852136323,66267494⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 70612846241 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 9,1619799186,15357062⟩,
  ⟨138,139,5,.progression 9,4681776624,43887701⟩,
  ⟨139,140,5,.progression 9,4493845122,41680034⟩,
  ⟨140,141,5,.progression 9,4285815596,39360484⟩,
  ⟨141,142,5,.progression 9,4110215675,37503547⟩,
  ⟨142,143,5,.progression 9,3920126652,35599410⟩,
  ⟨143,144,5,.progression 9,5002708617,45343146⟩,
  ⟨144,145,5,.progression 9,5965214548,54100978⟩,
  ⟨145,146,5,.progression 9,3400710848,30960518⟩,
  ⟨146,147,5,.progression 9,3289710996,30079908⟩,
  ⟨147,148,5,.progression 9,3149591227,29022213⟩,
  ⟨148,149,5,.progression 9,3009042312,28024845⟩,
  ⟨149,150,5,.progression 9,4829410836,45464786⟩,
  ⟨150,151,5,.progression 9,5539476750,52945979⟩,
  ⟨151,152,5,.progression 9,4400362844,42853865⟩,
  ⟨152,153,5,.progression 9,4239548397,41970016⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 66551510722 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3245599809,32825242⟩,
  ⟨154,155,5,.progression 9,4657365559,48231496⟩,
  ⟨155,156,5,.progression 9,2996853779,31674095⟩,
  ⟨156,157,5,.progression 9,4998899126,54422292⟩,
  ⟨157,158,4,.progression 9,3430548974,38367363⟩,
  ⟨158,159,4,.progression 9,3962945948,45535908⟩,
  ⟨159,160,4,.progression 9,3785752295,45005198⟩,
  ⟨160,161,4,.progression 9,4227133325,51995255⟩,
  ⟨161,162,4,.progression 9,5200636660,66287303⟩,
  ⟨162,163,4,.progression 9,4421306511,58495527⟩,
  ⟨163,192,4,.progression 9,3187470019,43634186⟩,
  ⟨192,193,4,.progression 9,4067906830,57891229⟩,
  ⟨193,194,4,.progression 9,3907438732,57680421⟩,
  ⟨194,195,2,.progression 9,4247093561,64731174⟩,
  ⟨195,196,3,.progression 9,2692179213,43046387⟩,
  ⟨196,197,3,.progression 9,5994255553,100298945⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 65863507915 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,3,.progression 9,3685560199,64436859⟩,
  ⟨198,199,3,.progression 9,5104950879,93074952⟩,
  ⟨199,200,3,.progression 9,3745649027,71640692⟩,
  ⟨200,201,1,.progression 9,3600128620,71712223⟩,
  ⟨201,202,1,.progression 9,3787214283,79007153⟩,
  ⟨202,256,1,.progression 9,3631026073,79156820⟩,
  ⟨256,257,1,.progression 9,4744228060,108189087⟩,
  ⟨257,258,1,.progression 8,3345233511,79475665⟩,
  ⟨258,260,1,.progression 8,4355369976,108361884⟩,
  ⟨260,261,1,.progression 8,4730101627,122869008⟩,
  ⟨261,262,1,.progression 8,3470215664,94050327⟩,
  ⟨262,264,1,.progression 8,3580249424,101436745⟩,
  ⟨264,265,1,.geometry,5652767929,160667656⟩,
  ⟨265,266,1,.geometry,3530956466,94594307⟩,
  ⟨266,267,1,.geometry,4068351857,102991589⟩,
  ⟨267,269,0,.geometry,3248572788,77690474⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 65789931824 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,0,.geometry,4368638757,99389603⟩,
  ⟨270,271,0,.geometry,4371711087,93906902⟩,
  ⟨271,273,0,.geometry,4199642625,85732766⟩,
  ⟨273,274,0,.geometry,4381058999,84452008⟩,
  ⟨274,275,0,.geometry,4023727831,73398258⟩,
  ⟨275,277,0,.geometry,4030835315,69688714⟩,
  ⟨277,278,0,.geometry,4022722894,65692525⟩,
  ⟨278,279,0,.geometry,4015303186,62035041⟩,
  ⟨279,281,0,.geometry,4437447138,64623677⟩,
  ⟨281,282,0,.geometry,3699140960,51037926⟩,
  ⟨282,283,0,.geometry,4368039451,56844812⟩,
  ⟨283,284,0,.geometry,4069992000,50091186⟩,
  ⟨284,286,0,.geometry,4172076519,48600169⟩,
  ⟨286,287,0,.geometry,4611931142,50569277⟩,
  ⟨287,288,11,.geometry,3949011890,40911852⟩,
  ⟨288,290,11,.geometry,4454849402,43765688⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 68216869600 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,11,.geometry,3524898930,32828500⟩,
  ⟨291,320,11,.geometry,4709615204,41521910⟩,
  ⟨320,322,11,.geometry,3921819897,32669974⟩,
  ⟨322,323,11,.geometry,3955713032,31240969⟩,
  ⟨323,325,11,.geometry,4697288090,35072340⟩,
  ⟨325,326,11,.geometry,4582714391,32234730⟩,
  ⟨326,327,11,.geometry,4317661575,28712644⟩,
  ⟨327,328,11,.geometry,4069090935,25584490⟩,
  ⟨328,330,11,.geometry,4142065686,24619317⟩,
  ⟨330,331,11,.geometry,4199308117,23540240⟩,
  ⟨331,332,11,.geometry,4105495144,21694953⟩,
  ⟨332,334,11,.geometry,4700505643,23449271⟩,
  ⟨334,335,11,.geometry,4392825999,20667498⟩,
  ⟨335,336,11,.geometry,4291397070,19023482⟩,
  ⟨336,340,11,.geometry,4191754546,17489451⟩,
  ⟨340,341,11,.geometry,4803073646,18888138⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 69034465812 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4630081336,17134051⟩,
  ⟨345,349,11,.geometry,4190592277,14570113⟩,
  ⟨349,352,11,.geometry,4572132395,14962449⟩,
  ⟨352,384,11,.geometry,4670782500,14377923⟩,
  ⟨384,389,11,.geometry,4308632386,12418311⟩,
  ⟨389,394,11,.geometry,4786374200,12982434⟩,
  ⟨394,398,11,.geometry,4898118191,12435818⟩,
  ⟨398,402,11,.geometry,4961213227,11810044⟩,
  ⟨402,407,10,.geometry,4904075025,10983752⟩,
  ⟨407,411,10,.geometry,4557233509,9647379⟩,
  ⟨411,418,10,.geometry,4894156020,9760983⟩,
  ⟨418,452,10,.geometry,4676614660,8805332⟩,
  ⟨452,458,10,.geometry,5195305448,9208731⟩,
  ⟨458,463,10,.geometry,4721204346,7877899⟩,
  ⟨463,470,10,.geometry,4856705904,7631838⟩,
  ⟨470,475,10,.geometry,5498037915,8120573⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 76503986969 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,10,.geometry,4987652552,6926703⟩,
  ⟨482,516,10,.geometry,5116205455,6672869⟩,
  ⟨516,522,10,.geometry,5031177741,6169601⟩,
  ⟨522,523,10,.geometry,461824578,546596⟩,
  ⟨523,528,10,.off,4656055422,0⟩,
  ⟨528,533,10,.off,5686715675,0⟩,
  ⟨533,540,10,.off,5048547197,0⟩,
  ⟨540,546,10,.off,5222013738,0⟩,
  ⟨546,581,10,.off,5529883639,0⟩,
  ⟨581,589,10,.off,5599655588,0⟩,
  ⟨589,596,10,.off,5545485190,0⟩,
  ⟨596,604,10,.off,5833663040,0⟩,
  ⟨604,609,10,.off,4730607746,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 59833 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 59833 63469803330 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 161243836228 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 74543163578) (y := 86700672650) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 137164356963 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 70612846241) (y := 66551510722) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 208929778120 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 71765421157) (y := 137164356963) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 370173614348 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 161243836228) (y := 208929778120) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 134006801424 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 65789931824) (y := 68216869600) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 199870309339 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 65863507915) (y := 134006801424) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_59833 (atoms : Atoms) : Ideal.Paid params 15427 59833 139973790299 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 59833)
    (x := 76503986969) (y := 63469803330) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_59833 (atoms : Atoms) : Ideal.Paid params 7073 59833 209008256111 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 59833)
    (x := 69034465812) (y := 139973790299) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_59833 atoms)

private theorem M689_59833 (atoms : Atoms) : Ideal.Paid params 689 59833 408878565450 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 59833)
    (x := 199870309339) (y := 209008256111) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_59833 atoms)

private theorem M23_59833 (atoms : Atoms) : Ideal.Paid params 23 59833 779052179798 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 59833)
    (x := 370173614348) (y := 408878565450) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_59833 atoms)

private theorem budget : ticks 220724975647 ≤ params.sharpMainLo - ticks 779052179798 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 220724975647 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 779052179798) (amount := 220724975647)
    valid logRange (M23_59833 atoms) budget

end Ideal.G080
