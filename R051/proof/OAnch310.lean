import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G310 and Blocks.VerifiedGroups.V310. -/
namespace Ideal.G310

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2327168888000000,2355094914656000,29,271906⟩
def heads : Array DesignQuote := #[
  ⟨1,4,9380704308551656854,3130071053953562859,6501587596396239327202905⟩,
  ⟨1,5,18173849654697570826,4957999687824081851,6039464948613173296592895⟩,
  ⟨2,5,23391405295950786244,5607017045467996459,5927918102596571151273237⟩,
  ⟨2,6,42626129853848375003,8809486396437217514,5578338254812398356566096⟩,
  ⟨2,7,68745468704541386234,12925406601242296233,5297479231806310812100529⟩,
  ⟨2,8,102899693480400614149,18031096947839777524,5089415390778590252080583⟩,
  ⟨3,8,155249191633776484964,23512797878078005853,5021796151465766359605287⟩,
  ⟨4,8,229737279813417790189,30328164750804978350,5005687350312800614187439⟩,
  ⟨5,8,311689613508605597996,36930833424476707447,5000933933579138590949386⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17903638868,648991629⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16713208008,569716253⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13935617103,405219117⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12546876570,333845827⟩,
  ⟨22,24,8,.progression 5,11951715225,305499150⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 5,10916326390,259427476⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86490081616 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 5,9661105705,209137436⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8665622807,172131345⟩,
  ⟨35,66,7,.progression 4,8380367211,162272958⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7621651766,137542479⟩,
  ⟨70,72,7,.progression 3,7186699201,123959755⟩,
  ⟨72,75,7,.progression 3,6989492572,117963554⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6454660601,102484542⟩,
  ⟨79,80,7,.progression 3,6142549490,94036933⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 2,5724718610,83033559⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68029430524 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 2,5250965657,71102301⟩,
  ⟨84,85,7,.progression 1,9988842867,130111264⟩,
  ⟨85,86,7,.progression 1,9433781997,117511566⟩,
  ⟨86,87,7,.progression 1,4507974602,54249947⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7899429865,86467372⟩,
  ⟨90,91,7,.progression 0,3719253127,38924774⟩,
  ⟨91,92,7,.progression 0,3665144409,37910595⟩,
  ⟨92,93,6,.progression 0,6796682302,66349059⟩,
  ⟨93,94,6,.progression 0,3247117069,30655920⟩,
  ⟨94,95,6,.progression 0,3128259981,28761514⟩,
  ⟨95,96,6,.progression 0,6000527806,53604760⟩,
  ⟨96,97,6,.progression 0,5667361552,48740874⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10470064973,85238353⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80625034506 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2419802527,18551391⟩,
  ⟨129,130,6,.progression 12,6773572970,49396755⟩,
  ⟨130,131,6,.progression 12,6453224527,45504014⟩,
  ⟨131,132,6,.progression 12,2037779367,13862158⟩,
  ⟨132,133,6,.progression 12,3936676877,26200930⟩,
  ⟨133,134,6,.progression 12,5641052149,36519777⟩,
  ⟨134,135,6,.progression 12,3632919179,23052138⟩,
  ⟨135,136,6,.progression 12,1748863485,10866913⟩,
  ⟨136,137,6,.progression 12,6578032302,39625836⟩,
  ⟨137,138,6,.progression 12,1551592881,9101494⟩,
  ⟨138,139,6,.progression 12,4477732193,25849083⟩,
  ⟨139,140,6,.progression 11,4290379855,24321567⟩,
  ⟨140,141,6,.progression 11,4082954885,22425686⟩,
  ⟨141,142,6,.progression 11,3907829764,20901637⟩,
  ⟨142,143,6,.progression 11,3718217008,19331724⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61636141072 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4734006738,24016306⟩,
  ⟨144,145,6,.progression 11,5629928352,27871342⟩,
  ⟨145,146,6,.progression 11,3199859269,15463602⟩,
  ⟨146,147,6,.progression 11,3089027218,14718926⟩,
  ⟨147,148,6,.progression 11,2949090857,13818611⟩,
  ⟨148,149,6,.progression 11,2808685786,12961914⟩,
  ⟨149,150,6,.progression 11,4495620795,20525260⟩,
  ⟨150,151,6,.progression 11,5139045936,23218107⟩,
  ⟨151,152,6,.progression 11,4066694737,18222603⟩,
  ⟨152,153,6,.progression 11,3905842689,17426696⟩,
  ⟨153,154,6,.progression 10,2978552586,13229612⟩,
  ⟨154,155,6,.progression 10,4256593633,18549350⟩,
  ⟨155,156,5,.progression 10,2729103200,11734039⟩,
  ⟨156,157,5,.progression 10,4526371523,19171166⟩,
  ⟨157,158,5,.progression 10,3096416101,12986324⟩,
  ⟨158,159,5,.progression 10,3567942368,14854191⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61451549837 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3397568731,14056043⟩,
  ⟨160,161,5,.progression 10,3781492509,15590953⟩,
  ⟨161,162,5,.progression 10,4636544916,19101013⟩,
  ⟨162,163,5,.progression 10,3927458772,16211506⟩,
  ⟨163,192,5,.progression 10,2821868377,11695453⟩,
  ⟨192,193,5,.progression 10,3587152929,14973717⟩,
  ⟨193,194,5,.progression 10,3432544260,14457665⟩,
  ⟨194,195,5,.progression 10,3720183706,15816287⟩,
  ⟨195,196,5,.progression 10,2352870420,10164985⟩,
  ⟨196,197,5,.progression 10,5230540564,22995745⟩,
  ⟨197,198,5,.progression 10,3210927474,14387884⟩,
  ⟨198,199,5,.progression 10,4440595636,20300380⟩,
  ⟨199,200,5,.progression 10,3252168932,15242706⟩,
  ⟨200,201,5,.progression 10,3121201899,14964705⟩,
  ⟨201,202,5,.progression 10,3280195265,16158236⟩,
  ⟨202,256,5,.progression 10,3141869644,15904621⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 57587205933 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4100861398,21376869⟩,
  ⟨257,258,5,.progression 10,2888703705,15490656⟩,
  ⟨258,260,5,.progression 10,3756334712,20861919⟩,
  ⟨260,261,5,.progression 10,4074627569,23406949⟩,
  ⟨261,262,5,.progression 10,2985659105,17747132⟩,
  ⟨262,264,5,.progression 10,3076213213,18967002⟩,
  ⟨264,265,5,.progression 10,4850642656,30972510⟩,
  ⟨265,266,4,.progression 10,3021782684,20088633⟩,
  ⟨266,267,4,.progression 10,3469748117,24004219⟩,
  ⟨267,269,4,.progression 10,2764485159,19934881⟩,
  ⟨269,270,4,.progression 10,3716869193,27842469⟩,
  ⟨270,271,4,.progression 10,3718544154,29111444⟩,
  ⟨271,273,4,.progression 10,3571343180,29079689⟩,
  ⟨273,274,4,.progression 10,3724580200,31704730⟩,
  ⟨274,275,4,.progression 10,3419828379,30384114⟩,
  ⟨275,277,4,.progression 10,3424885070,31720868⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 56957802578 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3416897521,33075405⟩,
  ⟨278,279,3,.progression 10,3407391501,34445690⟩,
  ⟨279,281,3,.progression 10,3754535857,39818722⟩,
  ⟨281,282,3,.progression 10,3121125515,34578907⟩,
  ⟨282,283,3,.progression 9,3674010716,42615647⟩,
  ⟨283,284,3,.progression 9,3412786154,41281991⟩,
  ⟨284,286,3,.progression 9,3487447917,43963765⟩,
  ⟨286,287,3,.progression 9,3841438556,50672334⟩,
  ⟨287,288,3,.progression 9,3289767259,45400799⟩,
  ⟨288,290,3,.geometry,3714562276,51155129⟩,
  ⟨290,291,3,.geometry,2941936473,38371289⟩,
  ⟨291,320,2,.geometry,3926144843,48532493⟩,
  ⟨320,322,2,.geometry,3262969760,38185983⟩,
  ⟨322,323,2,.geometry,3284849721,36515697⟩,
  ⟨323,325,2,.geometry,3892487333,40993947⟩,
  ⟨325,326,2,.geometry,3788771305,37677225⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 56874407730 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3561599831,33560462⟩,
  ⟨327,328,1,.geometry,3347393501,29904144⟩,
  ⟨328,330,1,.geometry,3396227933,28776002⟩,
  ⟨330,331,1,.geometry,3430994923,27514724⟩,
  ⟨331,332,1,.geometry,3342002741,25357872⟩,
  ⟨332,334,1,.geometry,3812196899,27408371⟩,
  ⟨334,335,1,.geometry,3548846863,24156920⟩,
  ⟨335,336,1,.geometry,3452842582,22235322⟩,
  ⟨336,340,1,.geometry,3358350250,20442278⟩,
  ⟨340,341,1,.geometry,3831723918,22077097⟩,
  ⟨341,345,1,.geometry,3677128358,20026845⟩,
  ⟨345,349,1,.geometry,3312367968,17030015⟩,
  ⟨349,352,0,.geometry,3596067238,17488574⟩,
  ⟨352,384,0,.geometry,3643556737,16805344⟩,
  ⟨384,389,0,.geometry,3330684969,14514873⟩,
  ⟨389,394,0,.geometry,3668390876,15174218⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 56672848648 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3718342747,14535298⟩,
  ⟨398,402,0,.geometry,3730544569,13803856⟩,
  ⟨402,407,0,.geometry,3669915062,12838045⟩,
  ⟨407,411,0,.geometry,3401606091,11276043⟩,
  ⟨411,418,0,.geometry,3642875344,11408801⟩,
  ⟨418,452,0,.geometry,3471275687,10291797⟩,
  ⟨452,458,0,.geometry,3844714923,10763269⟩,
  ⟨458,463,0,.geometry,3483089543,9207752⟩,
  ⟨463,470,0,.geometry,3571784350,8920126⟩,
  ⟨470,475,0,.geometry,4029975331,9491329⟩,
  ⟨475,482,0,.geometry,3643469536,8095903⟩,
  ⟨482,516,12,.geometry,3715609545,7799191⟩,
  ⟨516,522,12,.geometry,3624677933,7210944⟩,
  ⟨522,528,12,.geometry,3656802358,6890828⟩,
  ⟨528,533,12,.geometry,4027248595,7176288⟩,
  ⟨533,540,12,.geometry,3543381761,5974144⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 58930996989 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3631773405,5795305⟩,
  ⟨546,581,12,.geometry,3809429449,5747795⟩,
  ⟨581,589,12,.geometry,3819943941,5448623⟩,
  ⟨589,596,12,.geometry,3744972515,5046728⟩,
  ⟨596,604,12,.geometry,3899008535,4962970⟩,
  ⟨604,611,12,.geometry,3849811156,4632035⟩,
  ⟨611,647,12,.geometry,3711147090,4211443⟩,
  ⟨647,654,12,.geometry,3797524472,4068287⟩,
  ⟨654,662,12,.geometry,3757470524,3799685⟩,
  ⟨662,674,12,.geometry,4013064095,3824997⟩,
  ⟨674,716,12,.geometry,3885689732,3489169⟩,
  ⟨716,728,12,.geometry,4006281913,3387530⟩,
  ⟨728,769,12,.geometry,3960679903,3154641⟩,
  ⟨769,782,12,.geometry,3934028576,2947302⟩,
  ⟨782,795,12,.geometry,4134820050,2914104⟩,
  ⟨795,837,12,.geometry,4040085321,2678259⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 62061839550 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,4092213623,2549140⟩,
  ⟨852,866,12,.geometry,4137121789,2419403⟩,
  ⟨866,910,12,.geometry,4159199748,2283046⟩,
  ⟨910,924,12,.geometry,4186229614,2155834⟩,
  ⟨924,968,12,.geometry,4369501255,2110504⟩,
  ⟨968,981,11,.geometry,4324787123,1961114⟩,
  ⟨981,984,11,.geometry,752949960,329624⟩,
  ⟨984,1024,11,.off,3653301518,0⟩,
  ⟨1024,1037,11,.off,4285339807,0⟩,
  ⟨1037,1051,11,.off,4526414478,0⟩,
  ⟨1051,1097,11,.off,4364845524,0⟩,
  ⟨1097,1155,11,.off,4365134396,0⟩,
  ⟨1155,1182,11,.off,4546157108,0⟩,
  ⟨1182,1238,11,.off,4538198194,0⟩,
  ⟨1238,1291,11,.off,4606247633,0⟩,
  ⟨1291,1345,11,.off,4566056562,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 65487506997 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4749057445,0⟩,
  ⟨1372,1377,11,.off,4688391122,0⟩,
  ⟨1377,1410,11,.off,4705802512,0⟩,
  ⟨1410,1415,11,.off,4871699113,0⟩,
  ⟨1415,1420,11,.off,4803048923,0⟩,
  ⟨1420,1423,11,.off,4122212205,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 271906 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 271906 27940211320 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148654465030 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68029430524) (y := 80625034506) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235144546646 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86490081616) (y := 148654465030) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 119038755770 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61451549837) (y := 57587205933) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 180674896842 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61636141072) (y := 119038755770) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 415819443488 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235144546646) (y := 180674896842) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 113547256378 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 56874407730) (y := 56672848648) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 170505058956 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 56957802578) (y := 113547256378) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 120992836539 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 58930996989) (y := 62061839550) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_271906 (atoms : Atoms) : Ideal.Paid params 98458 271906 93427718317 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 271906)
    (x := 65487506997) (y := 27940211320) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_271906 (atoms : Atoms) : Ideal.Paid params 20670 271906 214420554856 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 271906)
    (x := 120992836539) (y := 93427718317) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_271906 atoms)

private theorem M1996_271906 (atoms : Atoms) : Ideal.Paid params 1996 271906 384925613812 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 271906)
    (x := 170505058956) (y := 214420554856) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_271906 atoms)

private theorem M29_271906 (atoms : Atoms) : Ideal.Paid params 29 271906 800745057300 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 271906)
    (x := 415819443488) (y := 384925613812) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_271906 atoms)

private theorem budget : ticks 199175381336 ≤ params.sharpMainLo - ticks 800745057300 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 199175381336 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 800745057300) (amount := 199175381336)
    valid logRange (M29_271906 atoms) budget

end Ideal.G310
