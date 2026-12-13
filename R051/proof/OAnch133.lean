import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G133 and Blocks.VerifiedGroups.V133. -/
namespace Ideal.G133

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨235263700000000,241145292500000,23,110637⟩
def heads : Array DesignQuote := #[
  ⟨1,4,28162406220540025606,9396958287049865577,6206061491122660561549361⟩,
  ⟨1,5,54560857251390058861,14884683270956939305,5764944375332079296145118⟩,
  ⟨1,6,93491814273435048072,22265365075155554197,5491147544841373683135587⟩,
  ⟨2,5,70224786649282102150,16833133939400349753,5658467830141249335530300⟩,
  ⟨2,6,127970539886302637920,26447443131711703361,5324777942980701869674935⟩,
  ⟨2,7,206385032600632397089,38804073320194597465,5056685213125219290269769⟩,
  ⟨3,7,296601486784588576999,48405536714322647999,5010893960803567714945837⟩,
  ⟨4,7,404143637753139873436,58384152743112476820,5001783244511197591827754⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22793266960,1043764352⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17922883492,669049287⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16732405921,590574459⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13954753136,427903973⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74134601580 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,7,.progression 4,12566013567,356877603⟩,
  ⟨22,24,7,.progression 4,11970860284,327294698⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,7,.progression 4,10935847622,279231675⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,7,.progression 3,9681963781,225575563⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,7,.progression 1,8687575325,185957554⟩,
  ⟨35,66,7,.progression 1,8402643586,175234908⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 1,7643716334,148337880⟩,
  ⟨70,72,6,.progression 1,7208419539,134050329⟩,
  ⟨72,75,6,.progression 1,7011061568,127886770⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86068548586 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 0,6475822089,111740272⟩,
  ⟨79,80,6,.progression 0,6163479341,102337986⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 0,5745346851,90445717⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 0,5271262065,78016440⟩,
  ⟨84,85,6,.progression 0,10029089660,143518614⟩,
  ⟨85,86,6,.progression 0,9473663043,130670943⟩,
  ⟨86,87,6,.progression 11,4527782176,60516967⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,7938377393,96059276⟩,
  ⟨90,91,6,.progression 11,3738598092,43360051⟩,
  ⟨91,92,6,.progression 11,3684461771,42299163⟩,
  ⟨92,93,6,.progression 11,6835095390,74695149⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 70856638449 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 11,3266768657,34716791⟩,
  ⟨94,95,6,.progression 11,3148265856,32739483⟩,
  ⟨95,96,6,.progression 11,6041311057,61392235⟩,
  ⟨96,97,6,.progression 11,5709158902,56323601⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,6,.progression 11,10556356177,100447721⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,6,.progression 10,2442006701,22473328⟩,
  ⟨129,130,6,.progression 10,6841771097,60303679⟩,
  ⟨130,131,6,.progression 10,6522490403,55880586⟩,
  ⟨131,132,6,.progression 10,2061252534,17144439⟩,
  ⟨132,133,6,.progression 10,3984104166,32561142⟩,
  ⟨133,134,6,.progression 10,5713119043,45689500⟩,
  ⟨134,135,6,.progression 10,3681419397,28994144⟩,
  ⟨135,136,6,.progression 10,1773357928,13751431⟩,
  ⟨136,137,6,.progression 10,6677548615,50666232⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 69032014845 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 10,1576129598,11758932⟩,
  ⟨138,139,5,.progression 10,4550294423,33638643⟩,
  ⟨139,140,5,.progression 10,4361841156,31982299⟩,
  ⟨140,141,5,.progression 10,4153207488,30241949⟩,
  ⟨141,142,5,.progression 10,3977071780,28848636⟩,
  ⟨142,143,5,.progression 9,3786375337,27259274⟩,
  ⟨143,144,5,.progression 9,4823620570,34137321⟩,
  ⟨144,145,5,.progression 9,5740338490,39978052⟩,
  ⟨145,146,5,.progression 9,3265122813,22411313⟩,
  ⟨146,147,5,.progression 9,3153688048,21481293⟩,
  ⟨147,148,5,.progression 9,3012998607,20358738⟩,
  ⟨148,149,5,.progression 9,2871849094,19292967⟩,
  ⟨149,150,5,.progression 9,4599923920,30817028⟩,
  ⟨150,151,5,.progression 9,5262894148,35232132⟩,
  ⟨151,152,5,.progression 9,4168811853,27970876⟩,
  ⟨152,153,5,.progression 9,4007163174,26992030⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 63753731982 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3058898771,20752480⟩,
  ⟨154,155,5,.progression 9,4376108899,29984970⟩,
  ⟨155,156,5,.progression 9,2808702751,19436088⟩,
  ⟨156,157,5,.progression 9,4668094035,32830008⟩,
  ⟨157,158,5,.progression 9,3198997725,22842978⟩,
  ⟨158,159,5,.progression 9,3692523431,26792287⟩,
  ⟨159,160,5,.progression 9,3523888776,26123401⟩,
  ⟨160,161,5,.progression 9,3930762785,29810935⟩,
  ⟨161,162,5,.progression 9,4830853288,37562670⟩,
  ⟨162,163,5,.progression 9,4102275163,32779739⟩,
  ⟨163,192,5,.progression 9,2954345907,24225007⟩,
  ⟨192,193,5,.progression 9,3765763830,31830402⟩,
  ⟨193,194,5,.progression 9,3612933398,31451156⟩,
  ⟨194,195,5,.progression 9,3924779397,35062518⟩,
  ⟨195,196,5,.progression 9,2490792751,23115310⟩,
  ⟨196,197,5,.progression 9,5555549339,53466079⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 60973336274 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,5,.progression 9,3421770953,34129111⟩,
  ⟨198,199,4,.progression 9,4745053718,49022312⟩,
  ⟨199,200,4,.progression 9,3479202488,37514592⟩,
  ⟨200,201,4,.progression 9,3342518859,37384743⟩,
  ⟨201,202,4,.progression 9,3516979092,41000127⟩,
  ⟨202,256,4,.progression 9,3372651835,40915623⟩,
  ⟨256,257,4,.progression 9,4407627986,55716183⟩,
  ⟨257,258,4,.progression 9,3108553859,40829743⟩,
  ⟨258,260,4,.progression 9,4048279223,55667525⟩,
  ⟨260,261,4,.progression 9,4397689603,63116790⟩,
  ⟨261,262,2,.progression 9,3227095349,48309739⟩,
  ⟨262,264,3,.progression 9,3322931014,52099653⟩,
  ⟨264,265,3,.progression 9,5232905628,85739046⟩,
  ⟨265,266,3,.progression 9,3259039884,56043585⟩,
  ⟨266,267,3,.progression 8,3744065338,67390419⟩,
  ⟨267,269,3,.progression 8,2984657116,56148504⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 60432049640 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,3,.progression 8,4014943289,78634423⟩,
  ⟨270,271,1,.progression 8,4016820152,82454157⟩,
  ⟨271,273,1,.progression 8,3856711907,82555609⟩,
  ⟨273,274,1,.geometry,4020864462,88157575⟩,
  ⟨274,275,1,.geometry,3690661947,76618808⟩,
  ⟨275,277,1,.geometry,3694912462,72746494⟩,
  ⟨277,278,1,.geometry,3684981017,68574959⟩,
  ⟨278,279,1,.geometry,3675677957,64756989⟩,
  ⟨279,281,1,.geometry,4059061271,67459204⟩,
  ⟨281,282,1,.geometry,3381304321,53277341⟩,
  ⟨282,283,1,.geometry,3989556875,59339015⟩,
  ⟨283,284,1,.geometry,3714423711,52289053⟩,
  ⟨284,286,1,.geometry,3804563758,50732610⟩,
  ⟨286,287,0,.geometry,4187106876,52788111⟩,
  ⟨287,288,0,.geometry,3582403700,42706942⟩,
  ⟨288,290,0,.geometry,4041236957,45685990⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 62454007942 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3197586112,34268908⟩,
  ⟨291,320,0,.geometry,4272225531,43343751⟩,
  ⟨320,322,0,.geometry,3557527241,34103417⟩,
  ⟨322,323,0,.geometry,3588199936,32611707⟩,
  ⟨323,325,0,.geometry,4260775974,36611178⟩,
  ⟨325,326,0,.geometry,4156731073,33649057⟩,
  ⟨326,327,0,.geometry,3916199151,29972429⟩,
  ⟨327,328,0,.geometry,3690619519,26707019⟩,
  ⟨328,330,0,.geometry,3756670753,25699492⟩,
  ⟨330,331,0,.geometry,3808430105,24573063⟩,
  ⟨331,332,0,.geometry,3723180652,22646807⟩,
  ⟨332,334,11,.geometry,4253811660,24478085⟩,
  ⟨334,335,11,.geometry,3957253403,21574256⟩,
  ⟨335,336,11,.geometry,3847453793,19858102⟩,
  ⟨336,340,11,.geometry,3739366858,18256759⟩,
  ⟨340,341,11,.geometry,4263245871,19716799⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 62437348461 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4088004683,17885746⟩,
  ⟨345,349,11,.geometry,3679420301,15209315⟩,
  ⟨349,352,11,.geometry,3992235885,15618852⟩,
  ⟨352,384,11,.geometry,4055080745,15008671⟩,
  ⟨384,389,11,.geometry,3717172987,12963079⟩,
  ⟨389,394,11,.geometry,4104887229,13551937⟩,
  ⟨394,398,11,.geometry,4173114563,12981328⟩,
  ⟨398,402,11,.geometry,4199264919,12328089⟩,
  ⟨402,407,11,.geometry,4143995068,11465537⟩,
  ⟨407,411,11,.geometry,3852948967,10070532⟩,
  ⟨411,418,11,.geometry,4140165911,10189102⟩,
  ⟨418,452,11,.geometry,3958361930,9191520⟩,
  ⟨452,458,11,.geometry,4400028950,9612593⟩,
  ⟨458,463,11,.geometry,4000942124,8223378⟩,
  ⟨463,470,11,.geometry,4118307609,7966507⟩,
  ⟨470,475,11,.geometry,4665141518,8476651⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 65479816226 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,11,.geometry,4234824563,7230411⟩,
  ⟨482,516,11,.geometry,4346885885,6965425⟩,
  ⟨516,522,11,.geometry,4277487558,6440071⟩,
  ⟨522,528,11,.geometry,4354476540,6154183⟩,
  ⟨528,533,11,.geometry,4841553998,6409135⟩,
  ⟨533,540,10,.geometry,4291570648,5335509⟩,
  ⟨540,546,10,.geometry,4409935412,5175795⟩,
  ⟨546,581,10,.geometry,4638137366,5133373⟩,
  ⟨581,589,10,.geometry,4663922556,4866190⟩,
  ⟨589,596,10,.geometry,4585667942,4507265⟩,
  ⟨596,604,10,.geometry,4788608797,4432470⟩,
  ⟨604,611,10,.geometry,4742573257,4136920⟩,
  ⟨611,644,10,.geometry,2788817345,2313263⟩,
  ⟨644,647,10,.off,1796772093,0⟩,
  ⟨647,654,10,.off,4708717679,0⟩,
  ⟨654,662,10,.off,4674709772,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 69975 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 69975 68213761421 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨662,674,10,.off,5010298844,0⟩,
  ⟨674,716,10,.off,4868892327,0⟩,
  ⟨716,728,10,.off,5038763411,0⟩,
  ⟨728,769,10,.off,5000283126,0⟩,
  ⟨769,782,10,.off,4986266589,0⟩,
  ⟨782,795,10,.off,5261788835,0⟩,
  ⟨795,837,10,.off,5162220783,0⟩,
  ⟨837,852,10,.off,5250840690,0⟩,
  ⟨852,866,10,.off,5331443366,0⟩,
  ⟨866,901,10,.off,2111506010,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 110637 69975 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 69975 110637 48022303981 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M39_152 (atoms : Atoms) : Ideal.Paid params 39 152 156925187035 [] :=
  Ideal.Paid.append (o := params) (a := 39) (b := 75) (c := 152)
    (x := 86068548586) (y := 70856638449) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M23_152 (atoms : Atoms) : Ideal.Paid params 23 152 231059788615 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 152)
    (x := 74134601580) (y := 156925187035) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M39_152 atoms)

private theorem M321_1491 (atoms : Atoms) : Ideal.Paid params 321 1491 124727068256 [] :=
  Ideal.Paid.append (o := params) (a := 321) (b := 689) (c := 1491)
    (x := 63753731982) (y := 60973336274) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M152_1491 (atoms : Atoms) : Ideal.Paid params 152 1491 193759083101 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 1491)
    (x := 69032014845) (y := 124727068256) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M321_1491 atoms)

private theorem M23_1491 (atoms : Atoms) : Ideal.Paid params 23 1491 424818871716 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 152) (c := 1491)
    (x := 231059788615) (y := 193759083101) (xs := []) (ys := [])
    (by decide) (by decide) (M23_152 atoms) (M152_1491 atoms)

private theorem M3245_15427 (atoms : Atoms) : Ideal.Paid params 3245 15427 124891356403 [] :=
  Ideal.Paid.append (o := params) (a := 3245) (b := 7073) (c := 15427)
    (x := 62454007942) (y := 62437348461) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1491_15427 (atoms : Atoms) : Ideal.Paid params 1491 15427 185323406043 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 15427)
    (x := 60432049640) (y := 124891356403) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M3245_15427 atoms)

private theorem M33664_110637 (atoms : Atoms) : Ideal.Paid params 33664 110637 116236065402 [] :=
  Ideal.Paid.append (o := params) (a := 33664) (b := 69975) (c := 110637)
    (x := 68213761421) (y := 48022303981) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M15427_110637 (atoms : Atoms) : Ideal.Paid params 15427 110637 181715881628 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 110637)
    (x := 65479816226) (y := 116236065402) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M33664_110637 atoms)

private theorem M1491_110637 (atoms : Atoms) : Ideal.Paid params 1491 110637 367039287671 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 15427) (c := 110637)
    (x := 185323406043) (y := 181715881628) (xs := []) (ys := [])
    (by decide) (by decide) (M1491_15427 atoms) (M15427_110637 atoms)

private theorem M23_110637 (atoms : Atoms) : Ideal.Paid params 23 110637 791858159387 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 1491) (c := 110637)
    (x := 424818871716) (y := 367039287671) (xs := []) (ys := [])
    (by decide) (by decide) (M23_1491 atoms) (M1491_110637 atoms)

private theorem budget : ticks 208030617400 ≤ params.sharpMainLo - ticks 791858159387 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 208030617400 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 791858159387) (amount := 208030617400)
    valid logRange (M23_110637 atoms) budget

end Ideal.G133
