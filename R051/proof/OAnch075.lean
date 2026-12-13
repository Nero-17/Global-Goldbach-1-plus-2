import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G075 and Blocks.VerifiedGroups.V075. -/
namespace Ideal.G075

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨49460539529505,51092737333978,23,51844⟩
def heads : Array DesignQuote := #[
  ⟨1,4,61421414285675667799,20494407856128688325,6206062536347001555095352⟩,
  ⟨1,5,118995666126618276176,32462926879720901323,5764945346263513699463574⟩,
  ⟨1,6,203902964564835019977,48559912577743237231,5491148469659969513209368⟩,
  ⟨2,5,153158166662475302185,36712423521805327511,5658468783139913182586938⟩,
  ⟨2,6,279099916456024532797,57680865417913370338,5324778839779343705589624⟩,
  ⟨2,7,450119615476127326759,84630204882271566796,5056686064771706689882380⟩,
  ⟨3,7,646878690446655082051,105570630582163335717,5010894804737896348547041⟩,
  ⟨4,7,881424466503954558898,127333611802964906543,5001784086911100173367865⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22861635251,1096222367⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 4,17993002716,721822967⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,6,.progression 4,16802714944,639421676⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,6,.progression 3,14020901885,466270658⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74601992464 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,6,.progression 1,12630152349,387231896⟩,
  ⟨22,24,6,.progression 1,12034154478,355241263⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,6,.progression 1,10997702487,303275485⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 1,9742134495,246608328⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 0,8746467829,204069761⟩,
  ⟨35,66,6,.progression 0,8461187014,192557626⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 0,7702422749,163688470⟩,
  ⟨70,72,6,.progression 0,7267468574,148360445⟩,
  ⟨72,75,6,.progression 0,7070280933,141750966⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86794755148 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 11,6535512704,124171022⟩,
  ⟨79,80,6,.progression 11,6223464509,113818413⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 11,5805753244,100726885⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5332178184,87048591⟩,
  ⟨84,85,6,.progression 11,10151516274,160330239⟩,
  ⟨85,86,6,.progression 11,9596759847,146200258⟩,
  ⟨86,87,6,.progression 11,4589597753,68053020⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,8063572340,111484249⟩,
  ⟨90,91,6,.progression 11,3801546874,51152320⟩,
  ⟨91,92,6,.progression 11,3747501388,50111340⟩,
  ⟨92,93,6,.progression 10,6962057768,89676100⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 71912233322 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,5,.progression 10,3329680291,41686677⟩,
  ⟨94,95,5,.progression 10,3210232624,39318488⟩,
  ⟨95,96,5,.progression 10,6163221752,73743176⟩,
  ⟨96,97,5,.progression 10,5828451385,67674741⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,5,.progression 10,10788239473,120749153⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,5,.progression 10,2498466461,27110208⟩,
  ⟨129,130,5,.progression 10,7007486608,74380660⟩,
  ⟨130,131,5,.progression 10,6685822207,70073900⟩,
  ⟨131,132,5,.progression 10,2114863428,21918894⟩,
  ⟨132,133,5,.progression 10,4090318594,42165948⟩,
  ⟨133,134,5,.progression 10,5870543162,60207005⟩,
  ⟨134,135,5,.progression 10,3785460879,38728048⟩,
  ⟨135,136,5,.progression 9,1824903161,18445960⟩,
  ⟨136,137,5,.progression 9,6880836084,68018107⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 70842747074 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 9,1627012998,15799138⟩,
  ⟨138,139,5,.progression 9,4703496266,45222800⟩,
  ⟨139,140,5,.progression 9,4515650955,43024922⟩,
  ⟨140,141,5,.progression 9,4307721227,40716722⟩,
  ⟨141,142,5,.progression 9,4132209814,38869842⟩,
  ⟨142,143,5,.progression 9,3942221131,36977122⟩,
  ⟨143,144,5,.progression 9,5032292304,47194242⟩,
  ⟨144,145,5,.progression 9,6002361989,56433952⟩,
  ⟨145,146,5,.progression 9,3423108735,32372765⟩,
  ⟨146,147,5,.progression 9,3312180726,31500318⟩,
  ⟨147,148,5,.progression 9,3172155062,30453337⟩,
  ⟨148,149,5,.progression 9,3031705360,29467268⟩,
  ⟨149,150,5,.progression 9,4867319947,47884457⟩,
  ⟨150,151,5,.progression 9,5585165631,55872139⟩,
  ⟨151,152,5,.progression 9,4438612921,45312394⟩,
  ⟨152,153,5,.progression 9,4277936281,44444238⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 67012697003 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3276441089,34819548⟩,
  ⟨154,155,5,.progression 9,4703826551,51245649⟩,
  ⟨155,156,4,.progression 9,3027003875,33695698⟩,
  ⟨156,157,4,.progression 9,5037677389,57989132⟩,
  ⟨157,158,4,.progression 9,3456189746,40931844⟩,
  ⟨158,159,4,.progression 9,3993827830,48632177⟩,
  ⟨159,160,4,.progression 9,3816770539,48124292⟩,
  ⟨160,161,4,.progression 9,4263474802,55659894⟩,
  ⟨161,162,4,.progression 9,5247560682,71032341⟩,
  ⟨162,163,4,.progression 9,4463197093,62743532⟩,
  ⟨163,192,4,.progression 9,3219008685,46840399⟩,
  ⟨192,193,2,.progression 9,4109529355,62196230⟩,
  ⟨193,194,3,.progression 9,3942398703,62013247⟩,
  ⟨194,195,3,.progression 9,4278553721,69632155⟩,
  ⟨195,196,3,.progression 9,2711452819,46338812⟩,
  ⟨196,197,3,.progression 9,6039432533,108035291⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 66486275653 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,3,.progression 9,3714728629,69443412⟩,
  ⟨198,199,3,.progression 9,5147255516,100352031⟩,
  ⟨199,200,1,.progression 9,3775697595,77278001⟩,
  ⟨200,201,1,.progression 9,3627886874,77382798⟩,
  ⟨201,202,1,.progression 9,3817885279,85285554⟩,
  ⟨202,256,1,.progression 9,3661826987,85473903⟩,
  ⟨256,257,1,.progression 8,4786410046,116812213⟩,
  ⟨257,258,1,.progression 8,3376289378,85644101⟩,
  ⟨258,260,1,.progression 8,4397917010,116832403⟩,
  ⟨260,261,1,.progression 8,4778529896,132530970⟩,
  ⟨261,262,1,.progression 8,3507405088,101485364⟩,
  ⟨262,264,1,.geometry,3620474660,106836911⟩,
  ⟨264,265,1,.geometry,5719120734,159858625⟩,
  ⟨265,266,1,.geometry,3574421692,94117985⟩,
  ⟨266,267,0,.geometry,4107619567,102472983⟩,
  ⟨267,269,0,.geometry,3274668090,77299270⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 66477243565 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,0,.geometry,4405321477,98889135⟩,
  ⟨270,271,0,.geometry,4410319653,93434043⟩,
  ⟨271,273,0,.geometry,4238409106,85301067⟩,
  ⟨273,274,0,.geometry,4423542752,84026759⟩,
  ⟨274,275,0,.geometry,4064618574,73028670⟩,
  ⟨275,277,0,.geometry,4073682472,69337805⟩,
  ⟨277,278,0,.geometry,4067552103,65361740⟩,
  ⟨278,279,0,.geometry,4062123270,61722673⟩,
  ⟨279,281,0,.geometry,4491711844,64298275⟩,
  ⟨281,282,0,.geometry,3746360722,50780933⟩,
  ⟨282,283,0,.geometry,4426407861,56558582⟩,
  ⟨283,284,0,.geometry,4126767732,49838963⟩,
  ⟨284,286,11,.geometry,4227075474,48355454⟩,
  ⟨286,287,11,.geometry,4653779664,50314648⟩,
  ⟨287,288,11,.geometry,3983373246,40705852⟩,
  ⟨288,290,11,.geometry,4495451432,43545319⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 68931997300 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,11,.geometry,3558541682,32663203⟩,
  ⟨291,320,11,.geometry,4756719114,41312842⟩,
  ⟨320,322,11,.geometry,3962965818,32505477⟩,
  ⟨322,323,11,.geometry,3999098891,31083669⟩,
  ⟨323,325,11,.geometry,4751240599,34895750⟩,
  ⟨325,326,11,.geometry,4637959293,32072430⟩,
  ⟨326,327,11,.geometry,4372097810,28568078⟩,
  ⟨327,328,11,.geometry,4122707802,25455676⟩,
  ⟨328,330,11,.geometry,4199076531,24495364⟩,
  ⟨330,331,11,.geometry,4259748272,23421721⟩,
  ⟨331,332,11,.geometry,4167262638,21585727⟩,
  ⟨332,334,11,.geometry,4774295295,23331214⟩,
  ⟨334,335,11,.geometry,4464778501,20563448⟩,
  ⟨335,336,11,.geometry,4364732330,18927711⟩,
  ⟨336,340,11,.geometry,4266484743,17401404⟩,
  ⟨340,341,11,.geometry,4892248124,18793052⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 69977034209 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4719627308,17047798⟩,
  ⟨345,349,11,.geometry,4275033086,14496770⟩,
  ⟨349,352,11,.geometry,4667925851,14887133⟩,
  ⟨352,384,11,.geometry,4772490645,14305552⟩,
  ⟨384,389,11,.geometry,4406335922,12355806⟩,
  ⟨389,394,11,.geometry,4898949445,12917093⟩,
  ⟨394,398,10,.geometry,5009806274,12373231⟩,
  ⟨398,402,10,.geometry,5041611795,11750609⟩,
  ⟨402,407,10,.geometry,4975697749,10928480⟩,
  ⟨407,411,10,.geometry,4626656969,9598835⟩,
  ⟨411,418,10,.geometry,4972052613,9711870⟩,
  ⟨418,452,10,.geometry,4754208641,8761031⟩,
  ⟨452,458,10,.geometry,5285276878,9162405⟩,
  ⟨458,463,10,.geometry,4806473514,7838272⟩,
  ⟨463,470,10,.geometry,4948087805,7593452⟩,
  ⟨470,475,10,.geometry,5605859642,8079734⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 77947902208 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,10,.geometry,5089486489,6891872⟩,
  ⟨482,515,10,.geometry,5224928871,6639226⟩,
  ⟨515,516,8,.off,0,0⟩,
  ⟨516,522,10,.off,5142319259,0⟩,
  ⟨522,528,10,.off,5235721803,0⟩,
  ⟨528,533,10,.off,5822385810,0⟩,
  ⟨533,540,10,.off,5173592589,0⟩,
  ⟨540,546,10,.off,5356161424,0⟩,
  ⟨546,581,10,.off,5677191718,0⟩,
  ⟨581,587,10,.off,4921266376,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 51844 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 51844 47656585437 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 161396747612 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 74601992464) (y := 86794755148) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 137855444077 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 70842747074) (y := 67012697003) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 209767677399 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 71912233322) (y := 137855444077) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 371164425011 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 161396747612) (y := 209767677399) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 135409240865 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 66477243565) (y := 68931997300) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 201895516518 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 66486275653) (y := 135409240865) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_51844 (atoms : Atoms) : Ideal.Paid params 15427 51844 125604487645 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 51844)
    (x := 77947902208) (y := 47656585437) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_51844 (atoms : Atoms) : Ideal.Paid params 7073 51844 195581521854 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 51844)
    (x := 69977034209) (y := 125604487645) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_51844 atoms)

private theorem M689_51844 (atoms : Atoms) : Ideal.Paid params 689 51844 397477038372 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 51844)
    (x := 201895516518) (y := 195581521854) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_51844 atoms)

private theorem M23_51844 (atoms : Atoms) : Ideal.Paid params 23 51844 768641463383 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 51844)
    (x := 371164425011) (y := 397477038372) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_51844 atoms)

private theorem budget : ticks 231117314064 ≤ params.sharpMainLo - ticks 768641463383 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 231117314064 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 768641463383) (amount := 231117314064)
    valid logRange (M23_51844 atoms) budget

end Ideal.G075
