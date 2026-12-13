import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G371 and Blocks.VerifiedGroups.V371. -/
namespace Ideal.G371

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4310730950352327,4332284605104088,29,343506⟩
def heads : Array DesignQuote := #[
  ⟨1,4,6892452477622516703,2299813861097163380,6501587518197619661039504⟩,
  ⟨1,5,13353197490727944065,3642881010950493700,6039464875972788851798951⟩,
  ⟨2,5,17186786151403392254,4119745302359091882,5927918031297829690947783⟩,
  ⟨2,6,31319459967458112725,6472753676975727052,5578338187718270177923140⟩,
  ⟨2,7,50510589347818496761,9496918360465697796,5297479168090248005065735⟩,
  ⟨2,8,75605333765069220633,13248314807119356387,5089415329565040089776787⟩,
  ⟨3,8,114069022515877602322,17275984327856736296,5021796091065514656906917⟩,
  ⟨4,8,168798997178478068388,22283562409051456647,5005687290106299437181724⟩,
  ⟨5,8,229013312574465312201,27134860885730557102,5000933873429809700213635⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17892190236,641281605⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16701688384,563052327⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13923910317,399083602⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12535061637,327608259⟩,
  ⟨22,24,8,.progression 5,11939850449,299214478⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10904717533,253054965⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86380713792 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9650648496,202646534⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8656075082,166998220⟩,
  ⟨35,66,7,.progression 5,8371020462,157532787⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7612225824,132857358⟩,
  ⟨70,72,7,.progression 4,7177225038,119679001⟩,
  ⟨72,75,7,.progression 4,6979994437,113991199⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6445096142,99309785⟩,
  ⟨79,80,7,.progression 3,6132943577,90853542⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5715053414,80135818⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67904286716 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5241228725,68929134⟩,
  ⟨84,85,7,.progression 2,9969285352,126203146⟩,
  ⟨85,86,7,.progression 2,9414130162,113818876⟩,
  ⟨86,87,7,.progression 2,4498111084,52479954⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7879482750,82956506⟩,
  ⟨90,91,7,.progression 1,3709230128,37342886⟩,
  ⟨91,92,7,.progression 1,3655108628,36403027⟩,
  ⟨92,93,7,.progression 1,6776540965,64029747⟩,
  ⟨93,94,7,.progression 0,3237526095,29570158⟩,
  ⟨94,95,7,.progression 0,3119045823,27669440⟩,
  ⟨95,96,7,.progression 0,5982910680,51406448⟩,
  ⟨96,97,7,.progression 0,5650799702,46523371⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10439677013,81266613⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80391676413 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 0,2412361877,17825870⟩,
  ⟨129,130,6,.progression 12,6751118289,47498358⟩,
  ⟨130,131,6,.progression 12,6430676768,43591111⟩,
  ⟨131,132,6,.progression 12,2030228798,13219118⟩,
  ⟨132,133,6,.progression 12,3921530873,24907881⟩,
  ⟨133,134,6,.progression 12,5618244909,34566451⟩,
  ⟨134,135,6,.progression 12,3617669796,21742991⟩,
  ⟨135,136,6,.progression 12,1741214394,10208541⟩,
  ⟨136,137,6,.progression 12,6547277841,36967624⟩,
  ⟨137,138,6,.progression 12,1543866949,8431107⟩,
  ⟨138,139,6,.progression 12,4454479318,23826216⟩,
  ⟨139,140,6,.progression 12,4267044237,22339411⟩,
  ⟨140,141,6,.progression 12,4059523460,20772763⟩,
  ⟨141,142,6,.progression 12,3884313373,19514465⟩,
  ⟨142,143,6,.progression 11,3694604290,18170141⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61337737220 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4702403707,22456330⟩,
  ⟨144,145,6,.progression 11,5590263445,25906250⟩,
  ⟨145,146,6,.progression 11,3175955279,14274681⟩,
  ⟨146,147,6,.progression 11,3065054260,13523544⟩,
  ⟨147,148,6,.progression 11,2925027558,12614748⟩,
  ⟨148,149,6,.progression 11,2784527243,11749106⟩,
  ⟨149,150,6,.progression 11,4455224688,18491541⟩,
  ⟨150,151,6,.progression 11,5090380579,20759791⟩,
  ⟨151,152,6,.progression 11,4025971306,16158125⟩,
  ⟨152,153,6,.progression 11,3864986964,15349796⟩,
  ⟨153,154,6,.progression 11,2945742273,11581613⟩,
  ⟨154,155,6,.progression 11,4207187057,16417017⟩,
  ⟨155,156,6,.progression 11,2696488661,10479056⟩,
  ⟨156,157,6,.progression 10,4472591588,17288885⟩,
  ⟨157,158,6,.progression 10,3059806528,11633005⟩,
  ⟨158,159,6,.progression 10,3525960866,13220238⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60839475728 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3357834980,12410045⟩,
  ⟨160,161,6,.progression 10,3737541177,13657062⟩,
  ⟨161,162,5,.progression 10,4582124665,16596978⟩,
  ⟨162,163,5,.progression 10,3878890423,13969763⟩,
  ⟨163,192,5,.progression 10,2785311711,10003481⟩,
  ⟨192,193,5,.progression 10,3538216873,12701895⟩,
  ⟨193,194,5,.progression 10,3383428712,12171160⟩,
  ⟨194,195,5,.progression 10,3664757366,13229958⟩,
  ⟨195,196,5,.progression 10,2315757687,8427518⟩,
  ⟨196,197,5,.progression 10,5143595890,18913146⟩,
  ⟨197,198,5,.progression 10,3154820492,11745842⟩,
  ⟨198,199,5,.progression 10,4359259540,16460144⟩,
  ⟨199,200,5,.progression 10,3189347743,12267804⟩,
  ⟨200,201,5,.progression 10,3058166227,11972248⟩,
  ⟨201,202,5,.progression 10,3210593252,12845019⟩,
  ⟨202,256,5,.progression 10,3072018289,12570990⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56641608080 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4005262668,16802607⟩,
  ⟨257,258,5,.progression 10,2818363037,12116962⟩,
  ⟨258,260,5,.progression 10,3660035374,16230284⟩,
  ⟨260,261,5,.progression 10,3965088551,18125023⟩,
  ⟨261,262,5,.progression 10,2901594496,13683486⟩,
  ⟨262,264,5,.progression 10,2985346064,14563243⟩,
  ⟨264,265,5,.progression 10,4700845623,23695558⟩,
  ⟨265,266,5,.progression 10,2927358277,15312662⟩,
  ⟨266,267,5,.progression 10,3362654131,18238675⟩,
  ⟨267,269,5,.progression 10,2680289275,15100934⟩,
  ⟨269,270,5,.progression 10,3605099109,21037764⟩,
  ⟨270,271,5,.progression 10,3608432037,21938106⟩,
  ⟨271,273,5,.progression 10,3467095899,21867022⟩,
  ⟨273,274,4,.progression 10,3612897745,23788278⟩,
  ⟨274,275,4,.progression 10,3312413318,22753387⟩,
  ⟨275,277,4,.progression 10,3312410680,23713892⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 55224154167 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3299307930,24685790⟩,
  ⟨278,279,4,.progression 10,3286759167,25671238⟩,
  ⟨279,281,4,.progression 10,3624433468,29634178⟩,
  ⟨281,282,4,.progression 10,3015193464,25704881⟩,
  ⟨282,283,4,.progression 10,3552240804,31679051⟩,
  ⟨283,284,4,.progression 10,3302359412,30739130⟩,
  ⟨284,286,4,.progression 10,3377396713,32784660⟩,
  ⟨286,287,3,.progression 9,3720855517,37822096⟩,
  ⟨287,288,3,.progression 9,3181476716,33836035⟩,
  ⟨288,290,3,.progression 9,3586716709,39821588⟩,
  ⟨290,291,3,.progression 9,2836096486,32879176⟩,
  ⟨291,320,3,.progression 9,3786602882,45887960⟩,
  ⟨320,322,3,.geometry,3150777258,38843551⟩,
  ⟨322,323,3,.geometry,3175613639,37144502⟩,
  ⟨323,325,3,.geometry,3767836212,41699869⟩,
  ⟨325,326,3,.geometry,3672581894,38326032⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 54883408008 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3457084628,34138377⟩,
  ⟨327,328,2,.geometry,3247099781,30419097⟩,
  ⟨328,330,2,.geometry,3292576492,29271528⟩,
  ⟨330,331,2,.geometry,3324217186,27988531⟩,
  ⟨331,332,2,.geometry,3235892544,25794538⟩,
  ⟨332,334,2,.geometry,3688737385,27880347⟩,
  ⟨334,335,2,.geometry,3431546554,24572904⟩,
  ⟨335,336,1,.geometry,3334912084,22618216⟩,
  ⟨336,340,1,.geometry,3238237516,20794296⟩,
  ⟨340,341,1,.geometry,3688465058,22457266⟩,
  ⟨341,345,1,.geometry,3533343662,20371708⟩,
  ⟨345,349,1,.geometry,3176848202,17323273⟩,
  ⟨349,352,1,.geometry,3443293057,17789728⟩,
  ⟨352,384,1,.geometry,3493640704,17094733⟩,
  ⟨384,389,1,.geometry,3198595931,14764820⟩,
  ⟨389,394,1,.geometry,3528104829,15435518⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54681310493 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3582058501,14785596⟩,
  ⟨398,402,1,.geometry,3599775623,14041558⟩,
  ⟨402,407,0,.geometry,3545255024,13059115⟩,
  ⟨407,411,0,.geometry,3280847222,11470216⟩,
  ⟨411,418,0,.geometry,3507463503,11605260⟩,
  ⟨418,452,0,.geometry,3336470966,10469021⟩,
  ⟨452,458,0,.geometry,3688503796,10948611⟩,
  ⟨458,463,0,.geometry,3335133120,9366307⟩,
  ⟨463,470,0,.geometry,3413316117,9073729⟩,
  ⟨470,475,0,.geometry,3843111849,9654767⟩,
  ⟨475,482,0,.geometry,3467088208,8235312⟩,
  ⟨482,516,0,.geometry,3535917489,7933491⟩,
  ⟨516,522,0,.geometry,3456969566,7335114⟩,
  ⟨522,528,0,.geometry,3495617489,7009485⟩,
  ⟨528,533,0,.geometry,3859146749,7299860⟩,
  ⟨533,540,0,.geometry,3403956064,6077015⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56508995743 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3497797746,5895096⟩,
  ⟨546,581,12,.geometry,3669277557,5846768⟩,
  ⟨581,589,12,.geometry,3672924182,5542443⟩,
  ⟨589,596,12,.geometry,3594215043,5133628⟩,
  ⟨596,604,12,.geometry,3734912918,5048427⟩,
  ⟨604,611,12,.geometry,3680625362,4711793⟩,
  ⟨611,647,12,.geometry,3540677348,4283958⟩,
  ⟨647,654,12,.geometry,3615449894,4138337⟩,
  ⟨654,662,12,.geometry,3569546134,3865110⟩,
  ⟨662,674,12,.geometry,3803629251,3890856⟩,
  ⟨674,716,12,.geometry,3674174836,3549245⟩,
  ⟨716,728,12,.geometry,3778917053,3445855⟩,
  ⟨728,769,12,.geometry,3726572768,3208956⟩,
  ⟨769,782,12,.geometry,3691802216,2998046⟩,
  ⟨782,795,12,.geometry,3869857581,2964276⟩,
  ⟨795,837,12,.geometry,3770849438,2724369⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 58958476490 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3808664991,2593026⟩,
  ⟨852,866,12,.geometry,3839158040,2461055⟩,
  ⟨866,910,12,.geometry,3848074876,2322349⟩,
  ⟨910,924,12,.geometry,3861184390,2192946⟩,
  ⟨924,968,12,.geometry,4017591659,2146835⟩,
  ⟨968,981,12,.geometry,3972279420,1994872⟩,
  ⟨981,1024,12,.geometry,4063986761,1917223⟩,
  ⟨1024,1037,12,.geometry,3968074692,1759189⟩,
  ⟨1037,1051,12,.geometry,4209240282,1750663⟩,
  ⟨1051,1097,12,.geometry,4076622427,1590908⟩,
  ⟨1097,1107,12,.geometry,1409080830,526233⟩,
  ⟨1107,1155,12,.off,2685178290,0⟩,
  ⟨1155,1182,11,.off,4272976339,0⟩,
  ⟨1182,1238,11,.off,4254283949,0⟩,
  ⟨1238,1291,11,.off,4306461158,0⟩,
  ⟨1291,1345,11,.off,4256937739,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 60871051142 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4414818447,0⟩,
  ⟨1372,1377,11,.off,4345420608,0⟩,
  ⟨1377,1410,11,.off,4348531932,0⟩,
  ⟨1410,1415,11,.off,4487675854,0⟩,
  ⟨1415,1420,11,.off,4410469507,0⟩,
  ⟨1420,1425,11,.off,4567267959,0⟩,
  ⟨1425,1429,11,.off,4502275475,0⟩,
  ⟨1429,1433,11,.off,4534649054,0⟩,
  ⟨1433,1439,11,.off,4729935333,0⟩,
  ⟨1439,1443,11,.off,4793318014,0⟩,
  ⟨1443,1474,11,.off,2896815137,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 343506 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 343506 48031177320 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148295963129 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67904286716) (y := 80391676413) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234676676921 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86380713792) (y := 148295963129) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117481083808 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60839475728) (y := 56641608080) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178818821028 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61337737220) (y := 117481083808) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413495497949 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234676676921) (y := 178818821028) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 109564718501 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 54883408008) (y := 54681310493) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 164788872668 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 55224154167) (y := 109564718501) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 115467472233 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56508995743) (y := 58958476490) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_343506 (atoms : Atoms) : Ideal.Paid params 98458 343506 108902228462 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 343506)
    (x := 60871051142) (y := 48031177320) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_343506 (atoms : Atoms) : Ideal.Paid params 20670 343506 224369700695 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 343506)
    (x := 115467472233) (y := 108902228462) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_343506 atoms)

private theorem M1996_343506 (atoms : Atoms) : Ideal.Paid params 1996 343506 389158573363 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 343506)
    (x := 164788872668) (y := 224369700695) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_343506 atoms)

private theorem M29_343506 (atoms : Atoms) : Ideal.Paid params 29 343506 802654071312 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 343506)
    (x := 413495497949) (y := 389158573363) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_343506 atoms)

private theorem budget : ticks 197287420002 ≤ params.sharpMainLo - ticks 802654071312 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 197287420002 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 802654071312) (amount := 197287420002)
    valid logRange (M29_343506 atoms) budget

end Ideal.G371
