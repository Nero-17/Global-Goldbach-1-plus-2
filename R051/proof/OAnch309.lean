import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G309 and Blocks.VerifiedGroups.V309. -/
namespace Ideal.G309

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2299574000000000,2327168888000000,29,271906⟩
def heads : Array DesignQuote := #[
  ⟨1,4,9436820722741772983,3148795460903808334,6501587598159816660367413⟩,
  ⟨1,5,18282567633134508389,4987658951851570418,6039464950251398319311886⟩,
  ⟨2,5,23531335247246927679,5640558798075719652,5927918104204538719746759⟩,
  ⟨2,6,42881124031927708029,8862185650053582607,5578338256325541224681048⟩,
  ⟨2,7,69156711639156155368,13002727712816858132,5297479233243269732918853⟩,
  ⟨2,8,103515250758606750044,18138960824151541910,5089415392159111161652082⟩,
  ⟨3,8,156177909215427989797,23653453853108319820,5021796152827945324848600⟩,
  ⟨4,8,231111593074790935568,30509590951379844745,5005687351670610013358371⟩,
  ⟨5,8,313554174325415790421,37151757468094884245,5000933934935658609967812⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17903897064,649124529⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16713467805,569850654⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13935881121,405357488⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12547143027,333986500⟩,
  ⟨22,24,8,.progression 5,11951982806,305640886⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 5,10916532161,259571193⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86492435234 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 5,9661313788,209283823⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8665832945,172234984⟩,
  ⟨35,66,7,.progression 4,8380578004,162377133⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7621864345,137648141⟩,
  ⟨70,72,7,.progression 3,7186912867,124029863⟩,
  ⟨72,75,7,.progression 3,6989706779,118033965⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6454876303,102555804⟩,
  ⟨79,80,7,.progression 3,6142766128,94108727⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 2,5724936584,83077498⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68032137681 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 2,5251185250,71146828⟩,
  ⟨84,85,7,.progression 1,9989283939,130187614⟩,
  ⟨85,86,7,.progression 1,9434225195,117588602⟩,
  ⟨86,87,7,.progression 1,4508197050,54288737⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7899879723,86546551⟩,
  ⟨90,91,7,.progression 0,3719479171,38948744⟩,
  ⟨91,92,7,.progression 0,3665370742,37934622⟩,
  ⟨92,93,6,.progression 0,6797008065,66397687⟩,
  ⟨93,94,6,.progression 0,3247280609,30680407⟩,
  ⟨94,95,6,.progression 0,3128424063,28786143⟩,
  ⟨95,96,6,.progression 0,6000857188,53654337⟩,
  ⟨96,97,6,.progression 0,5667692573,48790884⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10470731636,85294107⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80629860467 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2419970332,18565507⟩,
  ⟨129,130,6,.progression 12,6774079380,49439569⟩,
  ⟨130,131,6,.progression 12,6453733037,45547154⟩,
  ⟨131,132,6,.progression 12,2037949652,13876660⟩,
  ⟨132,133,6,.progression 12,3937018457,26230091⟩,
  ⟨133,134,6,.progression 12,5641566510,36563830⟩,
  ⟨134,135,6,.progression 12,3633263092,23081663⟩,
  ⟨135,136,6,.progression 12,1749035991,10881761⟩,
  ⟨136,137,6,.progression 12,6578725893,39685786⟩,
  ⟨137,138,6,.progression 12,1551767121,9116613⟩,
  ⟨138,139,6,.progression 12,4478256605,25894704⟩,
  ⟨139,140,6,.progression 11,4290906133,24347177⟩,
  ⟨140,141,6,.progression 11,4083483323,22451500⟩,
  ⟨141,142,6,.progression 11,3908360119,20927630⟩,
  ⟨142,143,6,.progression 11,3718749534,19357921⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61642832745 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4734719466,24051487⟩,
  ⟨144,145,6,.progression 11,5630822897,27915660⟩,
  ⟨145,146,6,.progression 11,3200398365,15490415⟩,
  ⟨146,147,6,.progression 11,3089567870,14745885⟩,
  ⟨147,148,6,.progression 11,2949633546,13845761⟩,
  ⟨148,149,6,.progression 11,2809230622,12989265⟩,
  ⟨149,150,6,.progression 11,4496531830,20571125⟩,
  ⟨150,151,6,.progression 11,5140143464,23273549⟩,
  ⟨151,152,6,.progression 11,4067613154,18269162⟩,
  ⟨152,153,6,.progression 11,3906764089,17473535⟩,
  ⟨153,154,6,.progression 10,2979292542,13253347⟩,
  ⟨154,155,6,.progression 10,4257707877,18585223⟩,
  ⟨155,156,5,.progression 10,2729635965,11758098⟩,
  ⟨156,157,5,.progression 10,4527308087,19213616⟩,
  ⟨157,158,5,.progression 10,3097087513,13016845⟩,
  ⟨158,159,5,.progression 10,3568750815,14891041⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61464552116 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3398380499,14093164⟩,
  ⟨160,161,5,.progression 10,3782443311,15634567⟩,
  ⟨161,162,5,.progression 10,4637772231,19157485⟩,
  ⟨162,163,5,.progression 10,3928554111,16262063⟩,
  ⟨163,192,5,.progression 10,2822692823,11733611⟩,
  ⟨192,193,5,.progression 10,3588256562,15024952⟩,
  ⟨193,194,5,.progression 10,3433651940,14509231⟩,
  ⟨194,195,5,.progression 10,3721433711,15874616⟩,
  ⟨195,196,5,.progression 10,2353707407,10204169⟩,
  ⟨196,197,5,.progression 10,5232501387,23087817⟩,
  ⟨197,198,5,.progression 10,3212192829,14447468⟩,
  ⟨198,199,5,.progression 10,4442429972,20386987⟩,
  ⟨199,200,5,.progression 10,3253585709,15309798⟩,
  ⟨200,201,5,.progression 10,3122623514,15032193⟩,
  ⟨201,202,5,.progression 10,3281764967,16232958⟩,
  ⟨202,256,5,.progression 10,3143444970,15979803⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 57608406825 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4103017392,21480031⟩,
  ⟨257,258,5,.progression 10,2890290066,15566741⟩,
  ⟨258,260,5,.progression 10,3758506507,20966374⟩,
  ⟨260,261,5,.progression 10,4077097953,23526070⟩,
  ⟨261,262,5,.progression 10,2987554975,17838778⟩,
  ⟨262,264,5,.progression 10,3078262498,19066318⟩,
  ⟨264,265,5,.progression 10,4854020960,31136623⟩,
  ⟨265,266,4,.progression 10,3023322982,20196343⟩,
  ⟨266,267,4,.progression 10,3471603260,24134247⟩,
  ⟨267,269,4,.progression 10,2766036898,20043899⟩,
  ⟨269,270,4,.progression 10,3719048966,27995933⟩,
  ⟨270,271,4,.progression 10,3720836526,29273221⟩,
  ⟨271,273,4,.progression 10,3573643312,29242353⟩,
  ⟨273,274,4,.progression 10,3727098923,31883266⟩,
  ⟨274,275,4,.progression 10,3422250861,30556206⟩,
  ⟨275,277,4,.progression 10,3427421653,31901445⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 56994821580 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3419549465,33264612⟩,
  ⟨278,279,3,.progression 10,3409212127,34643576⟩,
  ⟨279,281,3,.progression 10,3756644669,40048409⟩,
  ⟨281,282,3,.progression 10,3122959529,34779039⟩,
  ⟨282,283,3,.progression 9,3676276397,42855603⟩,
  ⟨283,284,3,.progression 9,3414988781,41515748⟩,
  ⟨284,286,3,.progression 9,3489800724,44213957⟩,
  ⟨286,287,3,.progression 9,3844158010,50962139⟩,
  ⟨287,288,3,.progression 9,3292209486,45661614⟩,
  ⟨288,290,3,.geometry,3717445518,51137889⟩,
  ⟨290,291,3,.geometry,2944323433,38358358⟩,
  ⟨291,320,2,.geometry,3928167190,48516137⟩,
  ⟨320,322,2,.geometry,3264735037,38173114⟩,
  ⟨322,323,2,.geometry,3286709856,36503391⟩,
  ⟨323,325,2,.geometry,3894798901,40980132⟩,
  ⟨325,326,2,.geometry,3791136527,37664528⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 56912393896 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3563928863,33549152⟩,
  ⟨327,328,1,.geometry,3349344026,29894066⟩,
  ⟨328,330,1,.geometry,3398300858,28766304⟩,
  ⟨330,331,1,.geometry,3433191375,27505452⟩,
  ⟨331,332,1,.geometry,3344246251,25349326⟩,
  ⟨332,334,1,.geometry,3814875722,27399135⟩,
  ⟨334,335,1,.geometry,3551457669,24148779⟩,
  ⟨335,336,1,.geometry,3455502214,22227828⟩,
  ⟨336,340,1,.geometry,3361059097,20435389⟩,
  ⟨340,341,1,.geometry,3834954769,22069656⟩,
  ⟨341,345,1,.geometry,3680371068,20020096⟩,
  ⟨345,349,1,.geometry,3315424283,17024276⟩,
  ⟨349,352,0,.geometry,3598146196,17482680⟩,
  ⟨352,384,0,.geometry,3645763425,16799681⟩,
  ⟨384,389,0,.geometry,3332804128,14509982⟩,
  ⟨389,394,0,.geometry,3670831924,15169105⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 56712552775 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3720938903,14530400⟩,
  ⟨398,402,0,.geometry,3733272247,13799204⟩,
  ⟨402,407,0,.geometry,3672726462,12833718⟩,
  ⟨407,411,0,.geometry,3404329510,11272243⟩,
  ⟨411,418,0,.geometry,3645929225,11404956⟩,
  ⟨418,452,0,.geometry,3474315876,10288329⟩,
  ⟨452,458,0,.geometry,3848237881,10759642⟩,
  ⟨458,463,0,.geometry,3486426336,9204649⟩,
  ⟨463,470,0,.geometry,3575358211,8917120⟩,
  ⟨470,475,0,.geometry,4034189577,9488131⟩,
  ⟨475,482,0,.geometry,3647447383,8093175⟩,
  ⟨482,516,12,.geometry,3717947238,7796563⟩,
  ⟨516,522,12,.geometry,3627066460,7208514⟩,
  ⟨522,528,12,.geometry,3659326224,6888506⟩,
  ⟨528,533,12,.geometry,4030162393,7173870⟩,
  ⟨533,540,12,.geometry,3546066521,5972131⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 58979371598 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3634652701,5793352⟩,
  ⟨546,581,12,.geometry,3812590230,5745859⟩,
  ⟨581,589,12,.geometry,3823259610,5446787⟩,
  ⟨589,596,12,.geometry,3748372479,5045028⟩,
  ⟨596,604,12,.geometry,3902709308,4961298⟩,
  ⟨604,611,12,.geometry,3853626725,4630474⟩,
  ⟨611,647,12,.geometry,3714991616,4210024⟩,
  ⟨647,654,12,.geometry,3801630716,4066917⟩,
  ⟨654,662,12,.geometry,3761708696,3798405⟩,
  ⟨662,674,12,.geometry,4017787383,3823708⟩,
  ⟨674,716,12,.geometry,3890459930,3487994⟩,
  ⟨716,728,12,.geometry,4011409568,3386388⟩,
  ⟨728,769,12,.geometry,3965959614,3153578⟩,
  ⟨769,782,12,.geometry,3939491395,2946309⟩,
  ⟨782,795,12,.geometry,4140795626,2913122⟩,
  ⟨795,837,12,.geometry,4046157274,2677357⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 62131689471 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,4098608365,2548281⟩,
  ⟨852,866,12,.geometry,4143841628,2418588⟩,
  ⟨866,910,12,.geometry,4166216404,2282277⟩,
  ⟨910,924,12,.geometry,4193560209,2155107⟩,
  ⟨924,968,12,.geometry,4377437710,2109793⟩,
  ⟨968,981,11,.geometry,4329341329,1960454⟩,
  ⟨981,983,11,.geometry,365589234,160214⟩,
  ⟨983,1024,11,.off,4045765344,0⟩,
  ⟨1024,1037,11,.off,4290255566,0⟩,
  ⟨1037,1051,11,.off,4531832815,0⟩,
  ⟨1051,1097,11,.off,4370292771,0⟩,
  ⟨1097,1155,11,.off,4370810830,0⟩,
  ⟨1155,1182,11,.off,4552318028,0⟩,
  ⟨1182,1238,11,.off,4544601181,0⟩,
  ⟨1238,1291,11,.off,4613008579,0⟩,
  ⟨1291,1345,11,.off,4573027976,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 65580142683 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4756595383,0⟩,
  ⟨1372,1377,11,.off,4696125978,0⟩,
  ⟨1377,1410,11,.off,4713859871,0⟩,
  ⟨1410,1415,11,.off,4880359812,0⟩,
  ⟨1415,1420,11,.off,4811902586,0⟩,
  ⟨1420,1423,11,.off,4130065880,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 271906 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 271906 27988909510 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148661998148 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68032137681) (y := 80629860467) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235154433382 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86492435234) (y := 148661998148) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 119072958941 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61464552116) (y := 57608406825) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 180715791686 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61642832745) (y := 119072958941) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 415870225068 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235154433382) (y := 180715791686) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 113624946671 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 56912393896) (y := 56712552775) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 170619768251 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 56994821580) (y := 113624946671) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 121111061069 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 58979371598) (y := 62131689471) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_271906 (atoms : Atoms) : Ideal.Paid params 98458 271906 93569052193 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 271906)
    (x := 65580142683) (y := 27988909510) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_271906 (atoms : Atoms) : Ideal.Paid params 20670 271906 214680113262 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 271906)
    (x := 121111061069) (y := 93569052193) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_271906 atoms)

private theorem M1996_271906 (atoms : Atoms) : Ideal.Paid params 1996 271906 385299881513 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 271906)
    (x := 170619768251) (y := 214680113262) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_271906 atoms)

private theorem M29_271906 (atoms : Atoms) : Ideal.Paid params 29 271906 801170106581 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 271906)
    (x := 415870225068) (y := 385299881513) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_271906 atoms)

private theorem budget : ticks 198749857834 ≤ params.sharpMainLo - ticks 801170106581 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 198749857834 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 801170106581) (amount := 198749857834)
    valid logRange (M29_271906 atoms) budget

end Ideal.G309
