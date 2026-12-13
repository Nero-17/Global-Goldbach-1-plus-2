import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G021 and Blocks.VerifiedGroups.V021. -/
namespace Ideal.G021

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨6906762437184,7252100559043,19,23094⟩
def heads : Array DesignQuote := #[
  ⟨1,4,155236596701951865882,51796916945381659648,5861284339822456132044806⟩,
  ⟨1,5,300749676451462505937,82045772641831578995,5444673443119389397169072⟩,
  ⟨1,6,515344379410039506505,122728784179641189624,5186087369303692803108272⟩,
  ⟨2,5,387091395237620678545,92785815787986831258,5344112192191062943923205⟩,
  ⟨2,6,705395991342942505267,145780791343817771419,5028960414728182719911605⟩,
  ⟨3,6,942686750174240693543,171424343729178967091,5003371167840171077791005⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3584,0,5,.progression 4,27938445857,1624459709⟩,
  ⟨0,1,6,.geometry,0,0⟩,
  ⟨1,2,6,.geometry,0,0⟩,
  ⟨2,3,6,.geometry,0,0⟩,
  ⟨3,4,5,.progression 2,22888171715,1151666809⟩,
  ⟨4,5,6,.geometry,0,0⟩,
  ⟨5,6,6,.geometry,0,0⟩,
  ⟨6,7,6,.geometry,0,0⟩,
  ⟨7,8,6,.geometry,0,0⟩,
  ⟨8,9,6,.geometry,0,0⟩,
  ⟨9,10,5,.progression 1,18019113507,754869045⟩,
  ⟨10,11,6,.geometry,0,0⟩,
  ⟨11,12,5,.progression 1,16829077239,670933405⟩,
  ⟨12,13,6,.geometry,0,0⟩,
  ⟨13,14,6,.geometry,0,0⟩,
  ⟨14,15,6,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 35 19 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 19 35 89876737286 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨15,16,6,.geometry,0,0⟩,
  ⟨16,17,6,.geometry,0,0⟩,
  ⟨17,18,5,.progression 0,14052702401,492447365⟩,
  ⟨18,19,6,.geometry,0,0⟩,
  ⟨19,20,6,.geometry,0,0⟩,
  ⟨20,22,5,.progression 0,12664769907,410911629⟩,
  ⟨22,24,5,.progression 0,12070002820,378571467⟩,
  ⟨24,25,6,.geometry,0,0⟩,
  ⟨25,27,5,.progression 0,11035732525,326082401⟩,
  ⟨27,28,6,.geometry,0,0⟩,
  ⟨28,29,6,.geometry,0,0⟩,
  ⟨29,31,5,.progression 9,9782890989,265003414⟩,
  ⟨31,32,6,.geometry,0,0⟩,
  ⟨32,33,6,.geometry,0,0⟩,
  ⟨33,35,5,.progression 9,8789466929,220025769⟩,
  ⟨35,66,5,.progression 9,8504852774,208097984⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 63 35 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 35 63 79201558374 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨66,67,6,.geometry,0,0⟩,
  ⟨67,70,5,.progression 9,7747877674,178203597⟩,
  ⟨70,72,5,.progression 9,7313972295,162345967⟩,
  ⟨72,75,5,.progression 9,7117277451,155514203⟩,
  ⟨75,76,6,.geometry,0,0⟩,
  ⟨76,79,4,.progression 9,6581876500,137904819⟩,
  ⟨79,80,4,.progression 9,6268908554,128320851⟩,
  ⟨80,81,6,.geometry,0,0⟩,
  ⟨81,82,4,.progression 9,5849984863,116231508⟩,
  ⟨82,83,6,.geometry,0,0⟩,
  ⟨83,84,4,.progression 8,5375057645,102057288⟩,
  ⟨84,85,4,.progression 8,10235840460,188606851⟩,
  ⟨85,86,4,.progression 8,9679551006,172700188⟩,
  ⟨86,87,4,.progression 8,4630426795,80672690⟩,
  ⟨87,88,6,.geometry,0,0⟩,
  ⟨88,89,6,.geometry,0,0⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 127 63 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 63 127 72223331205 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨89,90,4,.progression 8,8142298002,133690317⟩,
  ⟨90,91,4,.progression 8,3840324431,61699822⟩,
  ⟨91,92,4,.progression 8,3786147392,60534128⟩,
  ⟨92,93,4,.progression 8,7038043757,110214778⟩,
  ⟨93,94,4,.progression 8,3368154131,52237308⟩,
  ⟨94,95,4,.progression 8,3249599145,50088077⟩,
  ⟨95,96,4,.progression 8,6243898179,95750317⟩,
  ⟨96,97,4,.progression 8,5911681674,90284718⟩,
  ⟨97,98,6,.geometry,0,0⟩,
  ⟨98,99,4,.progression 7,10961486819,162498200⟩,
  ⟨99,128,6,.geometry,0,0⟩,
  ⟨128,129,4,.progression 7,2543366497,36799161⟩,
  ⟨129,130,4,.progression 7,7146173250,101776433⟩,
  ⟨130,131,4,.progression 7,6827192107,96444550⟩,
  ⟨131,132,4,.progression 7,2162952696,30370094⟩,
  ⟨132,133,4,.progression 7,4187704758,58678846⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 266 127 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 127 266 76550089587 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨133,134,4,.progression 7,6018946756,84274405⟩,
  ⟨134,135,4,.progression 7,3885539917,54451117⟩,
  ⟨135,136,4,.progression 7,1875555623,26348911⟩,
  ⟨136,137,4,.progression 7,7087304011,100336667⟩,
  ⟨137,138,4,.progression 7,1679509641,24036926⟩,
  ⟨138,139,4,.progression 7,4862701394,70239922⟩,
  ⟨139,140,4,.progression 7,4676703492,68365993⟩,
  ⟨140,141,4,.progression 7,4470860351,66420056⟩,
  ⟨141,142,4,.progression 7,4297150684,64883180⟩,
  ⟨142,143,4,.progression 7,4109155351,63331008⟩,
  ⟨143,144,4,.progression 7,5257279128,82741615⟩,
  ⟨144,145,4,.progression 7,6286766396,101404237⟩,
  ⟨145,146,2,.progression 7,3593362202,59694575⟩,
  ⟨146,147,2,.progression 7,3479992898,59038900⟩,
  ⟨147,148,3,.progression 7,3332159232,58271009⟩,
  ⟨148,149,3,.progression 7,3183777340,57572714⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 569 266 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 266 569 69138175651 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨149,150,3,.progression 7,5110298739,95117392⟩,
  ⟨150,151,3,.progression 7,5862312556,113105024⟩,
  ⟨151,152,3,.progression 7,4657399225,93489464⟩,
  ⟨152,153,1,.progression 7,4484721494,92993116⟩,
  ⟨153,154,1,.progression 7,3430491082,74007357⟩,
  ⟨154,155,1,.progression 7,4918446505,110549966⟩,
  ⟨155,156,1,.progression 7,3162582577,73508802⟩,
  ⟨156,157,1,.progression 7,5269999013,128315127⟩,
  ⟨157,158,1,.progression 7,3619454336,91536995⟩,
  ⟨158,159,1,.progression 7,4186875255,109774890⟩,
  ⟨159,160,1,.progression 7,4006541634,109765872⟩,
  ⟨160,161,1,.progression 7,4481409034,128131878⟩,
  ⟨161,162,1,.progression 7,5523529928,164927907⟩,
  ⟨162,163,1,.progression 7,4704909960,146850863⟩,
  ⟨163,192,1,.progression 7,3398031396,110349672⟩,
  ⟨192,193,0,.progression 7,4336402185,147509233⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1228 569 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 569 1228 72943338477 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨193,194,0,.progression 6,4159509891,147795851⟩,
  ⟨194,195,0,.progression 6,4517682495,166240417⟩,
  ⟨195,196,0,.progression 6,2866287065,110879671⟩,
  ⟨196,197,0,.progression 6,6391417812,259001168⟩,
  ⟨197,198,0,.progression 6,3935607754,166761953⟩,
  ⟨198,199,0,.geometry,5459315348,233017567⟩,
  ⟨199,200,0,.geometry,4012630664,161174301⟩,
  ⟨200,201,0,.geometry,3863192562,147403826⟩,
  ⟨201,202,0,.geometry,4074866452,146778164⟩,
  ⟨202,256,0,.geometry,3917179910,133551114⟩,
  ⟨256,257,0,.geometry,5132522429,165376294⟩,
  ⟨257,258,0,.geometry,3628793149,110942836⟩,
  ⟨258,260,0,.geometry,4740289916,136114960⟩,
  ⟨260,261,9,.geometry,5163373801,139857640⟩,
  ⟨261,262,9,.geometry,3783520185,97154670⟩,
  ⟨262,264,9,.geometry,3898398043,94660683⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 2671 1228 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1228 2671 71961298591 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨264,265,9,.geometry,6147312437,141639523⟩,
  ⟨265,266,9,.geometry,3834363866,83391366⟩,
  ⟨266,267,9,.geometry,4411688553,90794165⟩,
  ⟨267,269,9,.geometry,3522569273,68489509⟩,
  ⟨269,270,9,.geometry,4745792674,87618809⟩,
  ⟨270,271,9,.geometry,4759522829,82785454⟩,
  ⟨271,273,9,.geometry,4581376747,75579408⟩,
  ⟨273,274,9,.geometry,4790482318,74450358⟩,
  ⟨274,275,9,.geometry,4410033940,64705728⟩,
  ⟨275,277,9,.geometry,4428178749,61435530⟩,
  ⟨277,278,9,.geometry,4430646777,57912635⟩,
  ⟨278,279,9,.geometry,4433897386,54688330⟩,
  ⟨279,281,9,.geometry,4913960756,56970432⟩,
  ⟨281,282,9,.geometry,4107325348,44993640⟩,
  ⟨282,283,9,.geometry,4864463309,50112868⟩,
  ⟨283,284,9,.geometry,4545771119,44159084⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 5821 2671 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 2671 5821 74067112920 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨284,286,9,.geometry,4673530503,42844677⟩,
  ⟨286,287,9,.geometry,5183449068,44580635⟩,
  ⟨287,288,9,.geometry,4470600824,36066924⟩,
  ⟨288,290,9,.geometry,5082911981,38582841⟩,
  ⟨290,291,9,.geometry,4054553481,28940898⟩,
  ⟨291,320,9,.geometry,5463732579,36604872⟩,
  ⟨320,322,9,.geometry,4591223842,28801229⟩,
  ⟨322,323,9,.geometry,4671536687,27541490⟩,
  ⟨323,325,8,.geometry,5561123693,30919216⟩,
  ⟨325,326,8,.geometry,5437401864,28417686⟩,
  ⟨326,327,8,.geometry,5133842262,25312720⟩,
  ⟨327,328,8,.geometry,4848896950,22555032⟩,
  ⟨328,330,8,.geometry,4947028020,21704203⟩,
  ⟨330,331,8,.geometry,5027545481,20752960⟩,
  ⟨331,332,8,.geometry,4927566478,19126228⟩,
  ⟨332,334,8,.geometry,5655888401,20672905⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 12694 5821 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 5821 12694 80204256630 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨334,335,8,.geometry,5299506045,18220563⟩,
  ⟨335,336,8,.geometry,5191234979,16771265⟩,
  ⟨336,340,8,.geometry,5085063088,15418926⟩,
  ⟨340,341,8,.geometry,5843128848,16652114⟩,
  ⟨341,345,8,.geometry,5649345684,15105770⟩,
  ⟨345,349,8,.geometry,5128924292,12845429⟩,
  ⟨349,352,8,.geometry,5612998870,13191417⟩,
  ⟨352,384,8,.geometry,5752093155,12676176⟩,
  ⟨384,387,8,.geometry,3164104797,6583978⟩,
  ⟨387,389,8,.off,2159127027,0⟩,
  ⟨389,394,8,.off,5933571764,0⟩,
  ⟨394,398,8,.off,6093520672,0⟩,
  ⟨398,402,8,.off,6193471799,0⟩,
  ⟨402,404,8,.off,1736091965,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 23094 12694 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 12694 23094 68969648623 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private theorem M19_63 (atoms : Atoms) : Ideal.Paid params 19 63 169078295660 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 35) (c := 63)
    (x := 89876737286) (y := 79201558374) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M127_569 (atoms : Atoms) : Ideal.Paid params 127 569 145688265238 [] :=
  Ideal.Paid.append (o := params) (a := 127) (b := 266) (c := 569)
    (x := 76550089587) (y := 69138175651) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M63_569 (atoms : Atoms) : Ideal.Paid params 63 569 217911596443 [] :=
  Ideal.Paid.append (o := params) (a := 63) (b := 127) (c := 569)
    (x := 72223331205) (y := 145688265238) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M127_569 atoms)

private theorem M19_569 (atoms : Atoms) : Ideal.Paid params 19 569 386989892103 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 63) (c := 569)
    (x := 169078295660) (y := 217911596443) (xs := []) (ys := [])
    (by decide) (by decide) (M19_63 atoms) (M63_569 atoms)

private theorem M569_2671 (atoms : Atoms) : Ideal.Paid params 569 2671 144904637068 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 1228) (c := 2671)
    (x := 72943338477) (y := 71961298591) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M5821_23094 (atoms : Atoms) : Ideal.Paid params 5821 23094 149173905253 [] :=
  Ideal.Paid.append (o := params) (a := 5821) (b := 12694) (c := 23094)
    (x := 80204256630) (y := 68969648623) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M2671_23094 (atoms : Atoms) : Ideal.Paid params 2671 23094 223241018173 [] :=
  Ideal.Paid.append (o := params) (a := 2671) (b := 5821) (c := 23094)
    (x := 74067112920) (y := 149173905253) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M5821_23094 atoms)

private theorem M569_23094 (atoms : Atoms) : Ideal.Paid params 569 23094 368145655241 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 2671) (c := 23094)
    (x := 144904637068) (y := 223241018173) (xs := []) (ys := [])
    (by decide) (by decide) (M569_2671 atoms) (M2671_23094 atoms)

private theorem M19_23094 (atoms : Atoms) : Ideal.Paid params 19 23094 755135547344 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 569) (c := 23094)
    (x := 386989892103) (y := 368145655241) (xs := []) (ys := [])
    (by decide) (by decide) (M19_569 atoms) (M569_23094 atoms)

private theorem budget : ticks 244565455413 ≤ params.sharpMainLo - ticks 755135547344 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 244565455413 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 755135547344) (amount := 244565455413)
    valid logRange (M19_23094 atoms) budget

end Ideal.G021
