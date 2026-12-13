import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G134 and Blocks.VerifiedGroups.V134. -/
namespace Ideal.G134

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨241145292500000,247173924812500,23,110637⟩
def heads : Array DesignQuote := #[
  ⟨1,4,27816841308810138219,9281653994015092394,6206061480262609671586395⟩,
  ⟨1,5,53891372046561650551,14702042481333617480,5764944365243943788066773⟩,
  ⟨2,5,69363098678132725779,16626584910538846611,5658467820239438229975830⟩,
  ⟨2,6,126400287068034475382,26122922830596610926,5324777933662818132744393⟩,
  ⟨2,7,203852600504172975761,38327932413277874152,5056685204276473781122554⟩,
  ⟨3,7,292962062023567951941,47811582158037608211,5010893952034952789622134⟩,
  ⟨4,7,399184627281913460895,57667756729547510567,5001783235758525602731912⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,6,.progression 4,22792556604,1043219306⟩,
  ⟨4,5,7,.geometry,0,0⟩,
  ⟨5,6,7,.geometry,0,0⟩,
  ⟨6,7,7,.geometry,0,0⟩,
  ⟨7,8,7,.geometry,0,0⟩,
  ⟨8,9,7,.geometry,0,0⟩,
  ⟨9,10,6,.progression 4,17922154943,668481107⟩,
  ⟨10,11,7,.geometry,0,0⟩,
  ⟨11,12,6,.progression 4,16731672182,589999653⟩,
  ⟨12,13,7,.geometry,0,0⟩,
  ⟨13,14,7,.geometry,0,0⟩,
  ⟨14,15,7,.geometry,0,0⟩,
  ⟨15,16,7,.geometry,0,0⟩,
  ⟨16,17,7,.geometry,0,0⟩,
  ⟨17,18,6,.progression 4,13954005712,427311644⟩,
  ⟨18,19,7,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74129401151 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,7,.geometry,0,0⟩,
  ⟨20,22,6,.progression 3,12565258235,356482544⟩,
  ⟨22,24,6,.progression 3,11970101307,326896443⟩,
  ⟨24,25,7,.geometry,0,0⟩,
  ⟨25,27,6,.progression 3,10935081859,278827460⟩,
  ⟨27,28,7,.geometry,0,0⟩,
  ⟨28,29,7,.geometry,0,0⟩,
  ⟨29,31,6,.progression 2,9681188890,225326951⟩,
  ⟨31,32,7,.geometry,0,0⟩,
  ⟨32,33,7,.geometry,0,0⟩,
  ⟨33,35,6,.progression 2,8686792321,185734587⟩,
  ⟨35,66,6,.progression 1,8401857996,175019027⟩,
  ⟨66,67,7,.geometry,0,0⟩,
  ⟨67,70,5,.progression 1,7643106366,148118488⟩,
  ⟨70,72,5,.progression 1,7207806011,133828781⟩,
  ⟨72,75,5,.progression 1,7010446270,127664172⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86059537708 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,7,.geometry,0,0⟩,
  ⟨76,79,5,.progression 0,6475201895,111605590⟩,
  ⟨79,80,5,.progression 0,6162856086,102202139⟩,
  ⟨80,81,7,.geometry,0,0⟩,
  ⟨81,82,5,.progression 0,5744719220,90308215⟩,
  ⟨82,83,7,.geometry,0,0⟩,
  ⟨83,84,5,.progression 0,5270629138,77876918⟩,
  ⟨84,85,5,.progression 0,10027817630,143237213⟩,
  ⟨85,86,5,.progression 0,9472384050,130386873⟩,
  ⟨86,87,5,.progression 10,4527139904,60438666⟩,
  ⟨87,88,7,.geometry,0,0⟩,
  ⟨88,89,7,.geometry,0,0⟩,
  ⟨89,90,5,.progression 10,7937076600,95899008⟩,
  ⟨90,91,5,.progression 10,3737944045,43279088⟩,
  ⟨91,92,5,.progression 10,3683806781,42217993⟩,
  ⟨92,93,5,.progression 10,6833776233,74530721⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 70845334006 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,5,.progression 10,3266106299,34633948⟩,
  ⟨94,95,5,.progression 10,3147601206,32656122⟩,
  ⟨95,96,5,.progression 10,6039976620,61224351⟩,
  ⟨96,97,5,.progression 10,5707817542,56154143⟩,
  ⟨97,98,7,.geometry,0,0⟩,
  ⟨98,99,5,.progression 10,10553653947,100104392⟩,
  ⟨99,128,7,.geometry,0,0⟩,
  ⟨128,129,5,.progression 9,2441326330,22425150⟩,
  ⟨129,130,5,.progression 9,6839717345,60157417⟩,
  ⟨130,131,5,.progression 9,6520427787,55733116⟩,
  ⟨131,132,5,.progression 9,2060561696,17094832⟩,
  ⟨132,133,5,.progression 9,3982718217,32461346⟩,
  ⟨133,134,5,.progression 9,5711031717,45538661⟩,
  ⟨134,135,5,.progression 9,3680023603,28893008⟩,
  ⟨135,136,5,.progression 9,1772657707,13700546⟩,
  ⟨136,137,5,.progression 9,6674732677,50460632⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 69009590357 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,4,.progression 9,1575600912,11707046⟩,
  ⟨138,139,4,.progression 9,4548702634,33482009⟩,
  ⟨139,140,4,.progression 9,4360243050,31824590⟩,
  ⟨140,141,4,.progression 9,4151602069,30082991⟩,
  ⟨141,142,4,.progression 9,3975459874,28688573⟩,
  ⟨142,143,4,.progression 8,3784756077,27158304⟩,
  ⟨143,144,4,.progression 8,4821452441,34001657⟩,
  ⟨144,145,4,.progression 8,5737616028,39807073⟩,
  ⟨145,146,4,.progression 8,3263481317,22307812⟩,
  ⟨146,147,4,.progression 8,3152041287,21377194⟩,
  ⟨147,148,4,.progression 8,3011344948,20253853⟩,
  ⟨148,149,4,.progression 8,2870188164,19187255⟩,
  ⟨149,150,4,.progression 8,4597145637,30639695⟩,
  ⟨150,151,4,.progression 8,5259545701,35017679⟩,
  ⟨151,152,4,.progression 8,4166008581,27790695⟩,
  ⟨152,153,4,.progression 8,4004349803,26810699⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 63719675648 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,4,.progression 8,3056638475,20606321⟩,
  ⟨154,155,4,.progression 8,4372703866,29764068⟩,
  ⟨155,156,4,.progression 8,2806424900,19287928⟩,
  ⟨156,157,4,.progression 8,4664089144,32568601⟩,
  ⟨157,158,4,.progression 8,3196126328,22655032⟩,
  ⟨158,159,4,.progression 8,3689065608,26565367⟩,
  ⟨159,160,4,.progression 8,3520416289,25894809⟩,
  ⟨160,161,4,.progression 8,3926695042,29542360⟩,
  ⟨161,162,4,.progression 8,4825601906,37214915⟩,
  ⟨162,163,4,.progression 8,4097587876,32468410⟩,
  ⟨163,192,4,.progression 8,2950817459,23990029⟩,
  ⟨192,193,4,.progression 8,3761039936,31514896⟩,
  ⟨193,194,4,.progression 8,3608191635,31133611⟩,
  ⟨194,195,4,.progression 8,3919427856,34703334⟩,
  ⟨195,196,4,.progression 8,2487208945,22874015⟩,
  ⟨196,197,4,.progression 8,5547152452,52899096⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 60902870509 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,4,.progression 8,3416351652,33762190⟩,
  ⟨198,199,4,.progression 8,4739838152,48488989⟩,
  ⟨199,200,3,.progression 8,3475221673,37101444⟩,
  ⟨200,201,3,.progression 8,3338523491,36969157⟩,
  ⟨201,202,3,.progression 8,3512566358,40539995⟩,
  ⟨202,256,3,.progression 8,3368222183,40452655⟩,
  ⟨256,257,3,.progression 8,4401564016,55080919⟩,
  ⟨257,258,3,.progression 8,3104091006,40361211⟩,
  ⟨258,260,3,.progression 8,4042167715,55024293⟩,
  ⟨260,261,3,.progression 8,4390736102,62383248⟩,
  ⟨261,262,3,.progression 8,3221820955,47745389⟩,
  ⟨262,264,2,.progression 8,3319450688,51488069⟩,
  ⟨264,265,2,.progression 8,5227165698,84728439⟩,
  ⟨265,266,2,.progression 8,3255280566,55380308⟩,
  ⟨266,267,2,.progression 7,3739536032,66616643⟩,
  ⟨267,269,2,.progression 7,2980867235,55499618⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 60345026089 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,2,.progression 7,4009617855,77720820⟩,
  ⟨270,271,1,.progression 7,4012069532,81490855⟩,
  ⟨271,273,1,.progression 7,3851942955,81586845⟩,
  ⟨273,274,1,.geometry,4015639558,88223308⟩,
  ⟨274,275,1,.geometry,3685634183,76675937⟩,
  ⟨275,277,1,.geometry,3689645371,72800736⟩,
  ⟨277,278,1,.geometry,3679471623,68626091⟩,
  ⟨278,279,1,.geometry,3669925236,64805274⟩,
  ⟨279,281,1,.geometry,4052395476,67509503⟩,
  ⟨281,282,1,.geometry,3375505201,53317066⟩,
  ⟨282,283,1,.geometry,3982390269,59383259⟩,
  ⟨283,284,1,.geometry,3707454206,52328041⟩,
  ⟨284,286,1,.geometry,3797116624,50770437⟩,
  ⟨286,287,0,.geometry,4181963739,52827471⟩,
  ⟨287,288,0,.geometry,3577782185,42738785⟩,
  ⟨288,290,0,.geometry,4035777927,45720055⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 62360856423 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3193064283,34294460⟩,
  ⟨291,320,0,.geometry,4265896569,43376069⟩,
  ⟨320,322,0,.geometry,3552000712,34128845⟩,
  ⟨322,323,0,.geometry,3582374415,32636023⟩,
  ⟨323,325,0,.geometry,4253534050,36638475⟩,
  ⟨325,326,0,.geometry,4149318255,33674146⟩,
  ⟨326,327,0,.geometry,3908897197,29994777⟩,
  ⟨327,328,0,.geometry,3683429755,26726932⟩,
  ⟨328,330,0,.geometry,3749028272,25718653⟩,
  ⟨330,331,0,.geometry,3800330522,24591384⟩,
  ⟨331,332,0,.geometry,3714905837,22663692⟩,
  ⟨332,334,10,.geometry,4248403756,24496336⟩,
  ⟨334,335,10,.geometry,3951980140,21590341⟩,
  ⟨335,336,10,.geometry,3842079190,19872908⟩,
  ⟨336,340,10,.geometry,3733890023,18270371⟩,
  ⟨340,341,10,.geometry,4256710443,19731500⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 62334248331 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,10,.geometry,4081442029,17899081⟩,
  ⟨345,349,10,.geometry,3673231794,15220654⟩,
  ⟨349,352,10,.geometry,3985215364,15630497⟩,
  ⟨352,384,10,.geometry,4047626747,15019860⟩,
  ⟨384,389,10,.geometry,3710012480,12972744⟩,
  ⟨389,394,10,.geometry,4096636802,13562041⟩,
  ⟨394,398,10,.geometry,4164337301,12991006⟩,
  ⟨398,402,10,.geometry,4190040387,12337280⟩,
  ⟨402,407,10,.geometry,4134484686,11474085⟩,
  ⟨407,411,10,.geometry,3843733718,10078040⟩,
  ⟨411,418,10,.geometry,4129829568,10196698⟩,
  ⟨418,452,10,.geometry,3948069176,9198372⟩,
  ⟨452,458,10,.geometry,4388098450,9619759⟩,
  ⟨458,463,10,.geometry,3989638993,8229508⟩,
  ⟨463,470,10,.geometry,4106198199,7972446⟩,
  ⟨470,475,10,.geometry,4650858406,8482970⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 65330339141 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,10,.geometry,4221339092,7235800⟩,
  ⟨482,516,10,.geometry,4332490430,6970617⟩,
  ⟨516,522,10,.geometry,4262779068,6444871⟩,
  ⟨522,528,10,.geometry,4338934642,6158769⟩,
  ⟨528,533,10,.geometry,4823610907,6413911⟩,
  ⟨533,540,9,.geometry,4282406305,5339485⟩,
  ⟨540,546,9,.geometry,4400103978,5179652⟩,
  ⟨546,581,9,.geometry,4627341432,5137198⟩,
  ⟨581,589,9,.geometry,4652594095,4869816⟩,
  ⟨589,596,9,.geometry,4574047905,4510623⟩,
  ⟨596,604,9,.geometry,4775956838,4435772⟩,
  ⟨604,611,9,.geometry,4729524976,4140001⟩,
  ⟨611,645,9,.geometry,3500956651,2901133⟩,
  ⟨645,647,9,.off,1071744802,0⟩,
  ⟨647,654,9,.off,4694666970,0⟩,
  ⟨654,662,9,.off,4660203417,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 69975 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 69975 68018439156 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨662,674,9,.off,4994127296,0⟩,
  ⟨674,716,9,.off,4852555406,0⟩,
  ⟨716,728,9,.off,5021197191,0⟩,
  ⟨728,769,9,.off,4982190869,0⟩,
  ⟨769,782,9,.off,4967541510,0⟩,
  ⟨782,795,9,.off,5241300408,0⟩,
  ⟨795,837,9,.off,5141396142,0⟩,
  ⟨837,852,9,.off,5228902917,0⟩,
  ⟨852,866,9,.off,5308383929,0⟩,
  ⟨866,901,9,.off,2102153757,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 110637 69975 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 69975 110637 47839749425 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M39_152 (atoms : Atoms) : Ideal.Paid params 39 152 156904871714 [] :=
  Ideal.Paid.append (o := params) (a := 39) (b := 75) (c := 152)
    (x := 86059537708) (y := 70845334006) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M23_152 (atoms : Atoms) : Ideal.Paid params 23 152 231034272865 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 152)
    (x := 74129401151) (y := 156904871714) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M39_152 atoms)

private theorem M321_1491 (atoms : Atoms) : Ideal.Paid params 321 1491 124622546157 [] :=
  Ideal.Paid.append (o := params) (a := 321) (b := 689) (c := 1491)
    (x := 63719675648) (y := 60902870509) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M152_1491 (atoms : Atoms) : Ideal.Paid params 152 1491 193632136514 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 1491)
    (x := 69009590357) (y := 124622546157) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M321_1491 atoms)

private theorem M23_1491 (atoms : Atoms) : Ideal.Paid params 23 1491 424666409379 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 152) (c := 1491)
    (x := 231034272865) (y := 193632136514) (xs := []) (ys := [])
    (by decide) (by decide) (M23_152 atoms) (M152_1491 atoms)

private theorem M3245_15427 (atoms : Atoms) : Ideal.Paid params 3245 15427 124695104754 [] :=
  Ideal.Paid.append (o := params) (a := 3245) (b := 7073) (c := 15427)
    (x := 62360856423) (y := 62334248331) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1491_15427 (atoms : Atoms) : Ideal.Paid params 1491 15427 185040130843 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 15427)
    (x := 60345026089) (y := 124695104754) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M3245_15427 atoms)

private theorem M33664_110637 (atoms : Atoms) : Ideal.Paid params 33664 110637 115858188581 [] :=
  Ideal.Paid.append (o := params) (a := 33664) (b := 69975) (c := 110637)
    (x := 68018439156) (y := 47839749425) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M15427_110637 (atoms : Atoms) : Ideal.Paid params 15427 110637 181188527722 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 110637)
    (x := 65330339141) (y := 115858188581) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M33664_110637 atoms)

private theorem M1491_110637 (atoms : Atoms) : Ideal.Paid params 1491 110637 366228658565 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 15427) (c := 110637)
    (x := 185040130843) (y := 181188527722) (xs := []) (ys := [])
    (by decide) (by decide) (M1491_15427 atoms) (M15427_110637 atoms)

private theorem M23_110637 (atoms : Atoms) : Ideal.Paid params 23 110637 790895067944 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 1491) (c := 110637)
    (x := 424666409379) (y := 366228658565) (xs := []) (ys := [])
    (by decide) (by decide) (M23_1491 atoms) (M1491_110637 atoms)

private theorem budget : ticks 208995063019 ≤ params.sharpMainLo - ticks 790895067944 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 208995063019 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 790895067944) (amount := 208995063019)
    valid logRange (M23_110637 atoms) budget

end Ideal.G134
