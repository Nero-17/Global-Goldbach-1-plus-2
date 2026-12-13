import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G040 and Blocks.VerifiedGroups.V040. -/
namespace Ideal.G040

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨16000000000000,16528000000000,23,33725⟩
def heads : Array DesignQuote := #[
  ⟨1,4,107992066646621834226,36033360117480812391,6206063999898307453341886⟩,
  ⟨1,5,209219932439265015253,57076464123096247449,5764946705787888541217095⟩,
  ⟨1,6,358505187107948935718,85378256813794759544,5491149764615904388863777⟩,
  ⟨2,5,269284753892231801837,64547948241943974953,5658470117554339148635249⟩,
  ⟨2,6,490717196476196608517,101414757141669668339,5324780095500983462954642⟩,
  ⟨2,7,791406401810534748682,148797207059931838963,5056687257270082313775351⟩,
  ⟨3,7,1137350099487433243408,185614757757397196593,5010895986437499316072742⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,6,.progression 4,22946088921,1163551491⟩,
  ⟨4,5,7,.geometry,0,0⟩,
  ⟨5,6,7,.geometry,0,0⟩,
  ⟨6,7,7,.geometry,0,0⟩,
  ⟨7,8,7,.geometry,0,0⟩,
  ⟨8,9,7,.geometry,0,0⟩,
  ⟨9,10,6,.progression 3,18070061871,766478552⟩,
  ⟨10,11,7,.geometry,0,0⟩,
  ⟨11,12,6,.progression 3,16878336840,678958633⟩,
  ⟨12,13,7,.geometry,0,0⟩,
  ⟨13,14,7,.geometry,0,0⟩,
  ⟨14,15,7,.geometry,0,0⟩,
  ⟨15,16,7,.geometry,0,0⟩,
  ⟨16,17,7,.geometry,0,0⟩,
  ⟨17,18,6,.progression 1,14098052717,494372990⟩,
  ⟨18,19,7,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 75095902015 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,7,.geometry,0,0⟩,
  ⟨20,22,6,.progression 1,12708186683,414308218⟩,
  ⟨22,24,6,.progression 0,12112595996,381220123⟩,
  ⟨24,25,7,.geometry,0,0⟩,
  ⟨25,27,6,.progression 0,11076902231,325298012⟩,
  ⟨27,28,7,.geometry,0,0⟩,
  ⟨28,29,7,.geometry,0,0⟩,
  ⟨29,31,6,.progression 0,9822354045,264321725⟩,
  ⟨31,32,7,.geometry,0,0⟩,
  ⟨32,33,7,.geometry,0,0⟩,
  ⟨33,35,6,.progression 0,8827593726,221290211⟩,
  ⟨35,66,6,.progression 10,8542601827,208963664⟩,
  ⟨66,67,7,.geometry,0,0⟩,
  ⟨67,70,6,.progression 10,7784625446,177097207⟩,
  ⟨70,72,6,.progression 10,7350151018,160175659⟩,
  ⟨72,75,6,.progression 10,7153201877,152878176⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 87683765844 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,7,.geometry,0,0⟩,
  ⟨76,79,6,.progression 10,6619093504,134053615⟩,
  ⟨79,80,6,.progression 10,6307457752,123793688⟩,
  ⟨80,81,7,.geometry,0,0⟩,
  ⟨81,82,6,.progression 10,5890336295,110833824⟩,
  ⟨82,83,7,.geometry,0,0⟩,
  ⟨83,84,5,.progression 10,5413906814,97316343⟩,
  ⟨84,85,5,.progression 10,10310726386,181053403⟩,
  ⟨85,86,5,.progression 10,9751395811,167135833⟩,
  ⟨86,87,5,.progression 9,4665205310,78402321⟩,
  ⟨87,88,7,.geometry,0,0⟩,
  ⟨88,89,7,.geometry,0,0⟩,
  ⟨89,90,5,.progression 9,8205748486,127163944⟩,
  ⟨90,91,5,.progression 9,3870790637,58052830⟩,
  ⟨91,92,5,.progression 9,3816318412,56798319⟩,
  ⟨92,93,5,.progression 9,7095474427,101900233⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 73182958187 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,5,.progression 9,3396048021,47849620⟩,
  ⟨94,95,5,.progression 9,3276847929,45523291⟩,
  ⟨95,96,5,.progression 9,6297007305,86246704⟩,
  ⟨96,97,5,.progression 9,5962984942,80305538⟩,
  ⟨97,98,7,.geometry,0,0⟩,
  ⟨98,99,5,.progression 9,11059414136,146367571⟩,
  ⟨99,128,7,.geometry,0,0⟩,
  ⟨128,129,5,.progression 9,2566780082,33602904⟩,
  ⟨129,130,5,.progression 8,7213793001,92928737⟩,
  ⟨130,131,5,.progression 8,6893086201,87151756⟩,
  ⟨131,132,5,.progression 8,2184307893,27118916⟩,
  ⟨132,133,5,.progression 8,4229669109,51992072⟩,
  ⟨133,134,5,.progression 8,6080476702,73899383⟩,
  ⟨134,135,5,.progression 8,3925874980,47369772⟩,
  ⟨135,136,5,.progression 8,1895361229,22722247⟩,
  ⟨136,137,5,.progression 8,7164294900,85308353⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 73074333294 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 8,1698261623,20165375⟩,
  ⟨138,139,5,.progression 8,4918014562,58409140⟩,
  ⟨139,140,5,.progression 8,4731020529,56307943⟩,
  ⟨140,141,5,.progression 8,4524076476,54111841⟩,
  ⟨141,142,5,.progression 8,4349439217,52364304⟩,
  ⟨142,143,5,.progression 8,4160441559,50584336⟩,
  ⟨143,144,5,.progression 8,5324481354,65476923⟩,
  ⟨144,145,4,.progression 8,6366571549,79475982⟩,
  ⟨145,146,4,.progression 8,3632388091,46321081⟩,
  ⟨146,147,4,.progression 8,3515714925,45529249⟩,
  ⟨147,148,4,.progression 8,3368443553,44588088⟩,
  ⟨148,149,4,.progression 8,3220735329,43713621⟩,
  ⟨149,150,4,.progression 8,5172793945,71782767⟩,
  ⟨150,151,4,.progression 8,5938556828,84772876⟩,
  ⟨151,152,4,.progression 8,4722003268,69594491⟩,
  ⟨152,153,4,.progression 8,4553068775,68881325⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 71108090925 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,2,.progression 8,3488744678,54516663⟩,
  ⟨154,155,3,.progression 8,5003563599,81015467⟩,
  ⟨155,156,3,.progression 8,3214416685,53662417⟩,
  ⟨156,157,3,.progression 8,5349510001,93217667⟩,
  ⟨157,158,3,.progression 8,3670092548,66260398⟩,
  ⟨158,159,3,.progression 8,4240968422,79213022⟩,
  ⟨159,160,3,.progression 8,4052915531,78930575⟩,
  ⟨160,161,1,.progression 8,4524948880,91854353⟩,
  ⟨161,162,1,.progression 8,5564152355,117897540⟩,
  ⟨162,163,1,.progression 8,4727752717,104699700⟩,
  ⟨163,192,1,.progression 8,3406665748,78507123⟩,
  ⟨192,193,1,.progression 8,4345095096,104715339⟩,
  ⟨193,194,1,.progression 8,4171340337,104807168⟩,
  ⟨194,195,1,.progression 8,4533870229,118037556⟩,
  ⟨195,196,1,.progression 8,2879677843,78857028⟩,
  ⟨196,197,1,.progression 8,6427984191,184444675⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 71092335551 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,1,.progression 8,3962235123,118891513⟩,
  ⟨198,199,1,.progression 7,5501857860,171705048⟩,
  ⟨199,200,1,.progression 7,4048753498,132124478⟩,
  ⟨200,201,0,.progression 7,3893493492,132229294⟩,
  ⟨201,202,0,.progression 7,4096890787,145652765⟩,
  ⟨202,256,0,.geometry,3928947960,145340679⟩,
  ⟨256,257,0,.geometry,5134906349,179975296⟩,
  ⟨257,258,0,.geometry,3621672907,120736582⟩,
  ⟨258,260,0,.geometry,4716845985,148130823⟩,
  ⟨260,261,0,.geometry,5124328097,152203884⟩,
  ⟨261,262,0,.geometry,3760676972,105731205⟩,
  ⟨262,264,0,.geometry,3881312694,103017044⟩,
  ⟨264,265,0,.geometry,6130250086,154143018⟩,
  ⟨265,266,0,.geometry,3830739248,90752884⟩,
  ⟨266,267,0,.geometry,4415506114,98809164⟩,
  ⟨267,269,0,.geometry,3532403227,74535518⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 71654799594 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,0,.geometry,4767625222,95353469⟩,
  ⟨270,271,10,.geometry,4789160595,90093425⟩,
  ⟨271,273,10,.geometry,4599420374,82251243⟩,
  ⟨273,274,10,.geometry,4796604261,81022506⟩,
  ⟨274,275,10,.geometry,4404012113,70417645⟩,
  ⟨275,277,10,.geometry,4410422897,66858751⟩,
  ⟨277,278,10,.geometry,4400053709,63024853⟩,
  ⟨278,279,10,.geometry,4390450846,59515904⟩,
  ⟨279,281,10,.geometry,4850238034,61999433⟩,
  ⟨281,282,10,.geometry,4041846745,48965384⟩,
  ⟨282,283,10,.geometry,4770878533,54536479⟩,
  ⟨283,284,10,.geometry,4443672941,48057115⟩,
  ⟨284,286,10,.geometry,4553407175,46626657⟩,
  ⟨286,287,10,.geometry,5031324959,48515821⟩,
  ⟨287,288,10,.geometry,4322749519,39250569⟩,
  ⟨288,290,10,.geometry,4896464867,41988537⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 74466810581 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,10,.geometry,3890820523,31495478⟩,
  ⟨291,320,10,.geometry,5221949565,39835906⟩,
  ⟨320,322,10,.geometry,4369351096,31343422⟩,
  ⟨322,323,10,.geometry,4427607321,29972458⟩,
  ⟨323,325,10,.geometry,5284112488,33648282⟩,
  ⟨325,326,10,.geometry,5183595742,30925912⟩,
  ⟨326,327,10,.geometry,4909747296,27546854⟩,
  ⟨327,328,10,.geometry,4652264657,24545730⟩,
  ⟨328,330,10,.geometry,4762154622,23619767⟩,
  ⟨330,331,10,.geometry,4856696567,22584525⟩,
  ⟨331,332,10,.geometry,4777320640,20814180⟩,
  ⟨332,334,10,.geometry,5503092344,22497305⟩,
  ⟨334,335,9,.geometry,5138527746,19828491⟩,
  ⟨335,336,9,.geometry,5014616890,18251243⟩,
  ⟨336,340,9,.geometry,4892841320,16779514⟩,
  ⟨340,341,9,.geometry,5600311253,18121458⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 78896820595 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,9,.geometry,5392464156,16438605⟩,
  ⟨345,349,9,.geometry,4874810019,13978767⟩,
  ⟨349,352,9,.geometry,5312404511,14355216⟩,
  ⟨352,384,9,.geometry,5420493348,13794450⟩,
  ⟨384,389,9,.geometry,4993644540,11914399⟩,
  ⟨389,394,9,.geometry,5540526831,12455672⟩,
  ⟨394,398,9,.geometry,5662207354,11931282⟩,
  ⟨398,402,9,.geometry,5727500254,11330943⟩,
  ⟨402,407,9,.geometry,5683092559,10538221⟩,
  ⟨407,411,9,.geometry,5312330349,9256100⟩,
  ⟨411,414,9,.geometry,1732365751,2888424⟩,
  ⟨414,418,9,.off,4008084431,0⟩,
  ⟨418,452,9,.off,5520579643,0⟩,
  ⟨452,458,9,.off,6173896000,0⟩,
  ⟨458,463,9,.off,5648649888,0⟩,
  ⟨463,470,9,.off,5850637680,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 32061 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 32061 82982569393 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨470,475,9,.off,6670780432,0⟩,
  ⟨475,477,9,.off,156410784,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 33725 32061 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 32061 33725 6827191216 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 162779667859 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 75095902015) (y := 87683765844) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 144182424219 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 73074333294) (y := 71108090925) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 217365382406 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 73182958187) (y := 144182424219) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 380145050265 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 162779667859) (y := 217365382406) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 146121610175 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 71654799594) (y := 74466810581) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 217213945726 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 71092335551) (y := 146121610175) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_33725 (atoms : Atoms) : Ideal.Paid params 15427 33725 89809760609 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 32061) (c := 33725)
    (x := 82982569393) (y := 6827191216) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_33725 (atoms : Atoms) : Ideal.Paid params 7073 33725 168706581204 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 33725)
    (x := 78896820595) (y := 89809760609) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_33725 atoms)

private theorem M689_33725 (atoms : Atoms) : Ideal.Paid params 689 33725 385920526930 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 33725)
    (x := 217213945726) (y := 168706581204) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_33725 atoms)

private theorem M23_33725 (atoms : Atoms) : Ideal.Paid params 23 33725 766065577195 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 33725)
    (x := 380145050265) (y := 385920526930) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_33725 atoms)

private theorem budget : ticks 233512187242 ≤ params.sharpMainLo - ticks 766065577195 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 233512187242 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 766065577195) (amount := 233512187242)
    valid logRange (M23_33725 atoms) budget

end Ideal.G040
