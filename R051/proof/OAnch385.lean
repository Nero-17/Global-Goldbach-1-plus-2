import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G385 and Blocks.VerifiedGroups.V385. -/
namespace Ideal.G385

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4622487892120766,4645600331581369,29,343506⟩
def heads : Array DesignQuote := #[
  ⟨1,4,6655969614191260621,2220906384031590020,6501587510765638471458629⟩,
  ⟨1,5,12895043844804718489,3517892395703581566,6039464869069061227163776⟩,
  ⟨2,5,16597100583349959661,3978395294229816767,5927918024521611547506397⟩,
  ⟨2,6,30244876671781150428,6250671068049539036,5578338181341657640723006⟩,
  ⟨2,7,48777550636030210923,9171075525791866069,5297479162034686125871392⟩,
  ⟨2,8,73011284167123559686,12793760151856279638,5089415323747316512354626⟩,
  ⟨3,8,110155268643518141183,16683238819102727151,5021796085325086802594790⟩,
  ⟨4,8,163007436491277549548,21519005016179384771,5005687284384285594121541⟩,
  ⟨5,8,221155775308767631516,26203853620648312357,5000933867713229499817960⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17891102161,640498168⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16700593561,562260640⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13922797707,398500484⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12533938748,327015442⟩,
  ⟨22,24,8,.progression 5,11938722823,298617184⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10903581087,252449323⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86370077328 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9649500186,202029640⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8654916228,166371305⟩,
  ⟨35,66,8,.progression 5,8369916730,156902722⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7611329984,132412085⟩,
  ⟨70,72,7,.progression 4,7176324615,119229882⟩,
  ⟨72,75,7,.progression 4,6979091736,113540207⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6444187138,98853533⟩,
  ⟨79,80,7,.progression 3,6132030633,90550993⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5714134836,79830083⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67891152536 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5240303329,68619507⟩,
  ⟨84,85,7,.progression 2,9967426611,125824968⟩,
  ⟨85,86,7,.progression 2,9412262456,113437426⟩,
  ⟨86,87,7,.progression 2,4497173658,52287928⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7877586980,82622834⟩,
  ⟨90,91,7,.progression 1,3708277545,37174529⟩,
  ⟨91,92,7,.progression 1,3654154829,36234290⟩,
  ⟨92,93,7,.progression 1,6774621556,63688437⟩,
  ⟨93,94,7,.progression 0,3236562813,29466967⟩,
  ⟨94,95,7,.progression 0,3118079591,27565649⟩,
  ⟨95,96,7,.progression 0,5980971602,51197521⟩,
  ⟨96,97,7,.progression 0,5648851710,46312620⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10435755917,80839998⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80367301271 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 0,2411654719,17717953⟩,
  ⟨129,130,6,.progression 12,6748984201,47317935⟩,
  ⟨130,131,6,.progression 12,6428533833,43409309⟩,
  ⟨131,132,6,.progression 12,2029511194,13158004⟩,
  ⟨132,133,6,.progression 12,3920091401,24784990⟩,
  ⟨133,134,6,.progression 12,5616077314,34380807⟩,
  ⟨134,135,6,.progression 12,3616220498,21618570⟩,
  ⟨135,136,6,.progression 12,1740487427,10145969⟩,
  ⟨136,137,6,.progression 12,6544354943,36714988⟩,
  ⟨137,138,6,.progression 12,1543132678,8367394⟩,
  ⟨138,139,6,.progression 12,4452269370,23633963⟩,
  ⟨139,140,6,.progression 12,4264826425,22145931⟩,
  ⟨140,141,6,.progression 12,4057296542,20577859⟩,
  ⟨141,142,6,.progression 12,3882078380,19318301⟩,
  ⟨142,143,6,.progression 12,3692360142,18021938⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61309192978 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4699400162,22308070⟩,
  ⟨144,145,6,.progression 11,5586493700,25719488⟩,
  ⟨145,146,6,.progression 11,3173683449,14161686⟩,
  ⟨146,147,6,.progression 11,3062775875,13409935⟩,
  ⟨147,148,6,.progression 11,2922740587,12500334⟩,
  ⟨148,149,6,.progression 11,2782231220,11633841⟩,
  ⟨149,150,6,.progression 11,4451385451,18298256⟩,
  ⟨150,151,6,.progression 11,5085755434,20526153⟩,
  ⟨151,152,6,.progression 11,4022100960,15961917⟩,
  ⟨152,153,6,.progression 11,3861104044,15152408⟩,
  ⟨153,154,6,.progression 11,2942623988,11422580⟩,
  ⟨154,155,6,.progression 11,4202491467,16176760⟩,
  ⟨155,156,6,.progression 11,2693348523,10317969⟩,
  ⟨156,157,6,.progression 11,4467073124,17052051⟩,
  ⟨157,158,6,.progression 10,3055851371,11504385⟩,
  ⟨158,159,6,.progression 10,3521199557,13064948⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60779469693 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3353055417,12253610⟩,
  ⟨160,161,6,.progression 10,3731944468,13473265⟩,
  ⟨161,162,6,.progression 10,4575784795,16358995⟩,
  ⟨162,163,5,.progression 10,3874274498,13756708⟩,
  ⟨163,192,5,.progression 10,2781837374,9842676⟩,
  ⟨192,193,5,.progression 10,3533566001,12485982⟩,
  ⟨193,194,5,.progression 10,3378760780,11953852⟩,
  ⟨194,195,5,.progression 10,3659489658,12984154⟩,
  ⟨195,196,5,.progression 10,2312230501,8262389⟩,
  ⟨196,197,5,.progression 10,5135332687,18525136⟩,
  ⟨197,198,5,.progression 10,3149488096,11494743⟩,
  ⟨198,199,5,.progression 10,4351529375,16095169⟩,
  ⟨199,200,5,.progression 10,3183377231,11985070⟩,
  ⟨200,201,5,.progression 10,3052175331,11687846⟩,
  ⟨201,202,5,.progression 10,3203978291,12530132⟩,
  ⟨202,256,5,.progression 10,3065379631,12254163⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56548148024 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3996176986,16367870⟩,
  ⟨257,258,5,.progression 10,2811677875,11796327⟩,
  ⟨258,260,5,.progression 10,3650883106,15790095⟩,
  ⟨260,261,5,.progression 10,3954677986,17623030⟩,
  ⟨261,262,5,.progression 10,2893605013,13297277⟩,
  ⟨262,264,5,.progression 10,2976710069,14144711⟩,
  ⟨264,265,5,.progression 10,4686608946,23003958⟩,
  ⟨265,266,5,.progression 10,2918038529,14858755⟩,
  ⟨266,267,5,.progression 10,3351430546,17690719⟩,
  ⟨267,269,5,.progression 10,2670902266,14641517⟩,
  ⟨269,270,5,.progression 10,3591914160,20391046⟩,
  ⟨270,271,5,.progression 10,3594567501,21256354⟩,
  ⟨271,273,5,.progression 10,3453185738,21181531⟩,
  ⟨273,274,4,.progression 10,3602283468,23035900⟩,
  ⟨274,275,4,.progression 10,3302204613,22028164⟩,
  ⟨275,277,4,.progression 10,3301721138,22952911⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 55046648105 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3288132240,23888443⟩,
  ⟨278,279,4,.progression 10,3275095503,24837315⟩,
  ⟨279,281,4,.progression 10,3610925369,28666241⟩,
  ⟨281,282,4,.progression 10,3003447021,24861495⟩,
  ⟨282,283,4,.progression 10,3537731497,30635076⟩,
  ⟨283,284,4,.progression 10,3288255609,29722302⟩,
  ⟨284,286,4,.progression 10,3362333065,31696522⟩,
  ⟨286,287,4,.progression 10,3706303407,36582434⟩,
  ⟨287,288,3,.progression 9,3171184805,32736922⟩,
  ⟨288,290,3,.progression 9,3574566293,38521420⟩,
  ⟨290,291,3,.progression 9,2826037476,31800679⟩,
  ⟨291,320,3,.progression 9,3772531524,44376262⟩,
  ⟨320,322,3,.progression 9,3138496836,38646689⟩,
  ⟨322,323,3,.geometry,3162675538,37216538⟩,
  ⟨323,325,3,.geometry,3751761036,41780739⟩,
  ⟨325,326,3,.geometry,3656136664,38400359⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 54659983319 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3440893828,34204583⟩,
  ⟨327,328,2,.geometry,3237439031,30478090⟩,
  ⟨328,330,2,.geometry,3282310943,29328295⟩,
  ⟨330,331,2,.geometry,3313341464,28042810⟩,
  ⟨331,332,2,.geometry,3224785401,25844562⟩,
  ⟨332,334,2,.geometry,3675476913,27934416⟩,
  ⟨334,335,2,.geometry,3418624547,24620559⟩,
  ⟨335,336,2,.geometry,3323132928,22662080⟩,
  ⟨336,340,1,.geometry,3226822027,20834623⟩,
  ⟨340,341,1,.geometry,3674849766,22500818⟩,
  ⟨341,345,1,.geometry,3519678395,20411216⟩,
  ⟨345,349,1,.geometry,3163968431,17356868⟩,
  ⟨349,352,1,.geometry,3428688621,17824228⟩,
  ⟨352,384,1,.geometry,3478141869,17127885⟩,
  ⟨384,389,1,.geometry,3183714796,14793454⟩,
  ⟨389,394,1,.geometry,3510966391,15465453⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54472265291 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3563834554,14814270⟩,
  ⟨398,402,1,.geometry,3580631956,14068789⟩,
  ⟨402,407,1,.geometry,3527746348,13084441⟩,
  ⟨407,411,0,.geometry,3269370324,11492460⟩,
  ⟨411,418,0,.geometry,3494593990,11627766⟩,
  ⟨418,452,0,.geometry,3323659154,10489323⟩,
  ⟨452,458,0,.geometry,3673657523,10969843⟩,
  ⟨458,463,0,.geometry,3321071373,9384472⟩,
  ⟨463,470,0,.geometry,3398255329,9091326⟩,
  ⟨470,475,0,.geometry,3825352382,9673491⟩,
  ⟨475,482,0,.geometry,3450324963,8251283⟩,
  ⟨482,516,0,.geometry,3518027838,7948876⟩,
  ⟨516,522,0,.geometry,3438695593,7349339⟩,
  ⟨522,528,0,.geometry,3476313036,7023078⟩,
  ⟨528,533,0,.geometry,3836865618,7314016⟩,
  ⟨533,540,0,.geometry,3383431570,6088800⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56240503124 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3475791580,5906528⟩,
  ⟨546,581,0,.geometry,3654584086,5858106⟩,
  ⟨581,589,12,.geometry,3658951454,5553192⟩,
  ⟨589,596,12,.geometry,3579887084,5143583⟩,
  ⟨596,604,12,.geometry,3719317305,5058217⟩,
  ⟨604,611,12,.geometry,3664545979,4720930⟩,
  ⟨611,647,12,.geometry,3524475939,4292266⟩,
  ⟨647,654,12,.geometry,3598145564,4146362⟩,
  ⟨654,662,12,.geometry,3551685839,3872605⟩,
  ⟨662,674,12,.geometry,3783724606,3898401⟩,
  ⟨674,716,12,.geometry,3654072504,3556128⟩,
  ⟨716,728,12,.geometry,3757308344,3452537⟩,
  ⟨728,769,12,.geometry,3704323274,3215178⟩,
  ⟨769,782,12,.geometry,3668781073,3003860⟩,
  ⟨782,795,12,.geometry,3844675602,2970024⟩,
  ⟨795,837,12,.geometry,3745261316,2729652⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 58652909118 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3781716588,2598054⟩,
  ⟨852,866,12,.geometry,3810839627,2465827⟩,
  ⟨866,910,12,.geometry,3818505633,2326852⟩,
  ⟨910,924,12,.geometry,3830292160,2197198⟩,
  ⟨924,968,12,.geometry,3984146244,2150997⟩,
  ⟨968,981,12,.geometry,3937876022,1998739⟩,
  ⟨981,1024,12,.geometry,4027388839,1920940⟩,
  ⟨1024,1037,12,.geometry,3930959609,1762599⟩,
  ⟨1037,1051,12,.geometry,4168341404,1754056⟩,
  ⟨1051,1097,12,.geometry,4035515964,1593992⟩,
  ⟨1097,1121,12,.geometry,3303742815,1231135⟩,
  ⟨1121,1155,12,.off,747935569,0⟩,
  ⟨1155,1182,12,.off,4238098562,0⟩,
  ⟨1182,1238,11,.off,4227300798,0⟩,
  ⟨1238,1291,11,.off,4277969513,0⟩,
  ⟨1291,1345,11,.off,4227559150,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 60370188886 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4383052442,0⟩,
  ⟨1372,1377,11,.off,4312824761,0⟩,
  ⟨1377,1410,11,.off,4314577010,0⟩,
  ⟨1410,1415,11,.off,4451178362,0⟩,
  ⟨1415,1420,11,.off,4373158840,0⟩,
  ⟨1420,1425,11,.off,4527082917,0⟩,
  ⟨1425,1429,11,.off,4461106800,0⟩,
  ⟨1429,1433,11,.off,4491570066,0⟩,
  ⟨1433,1439,11,.off,4683279721,0⟩,
  ⟨1439,1443,11,.off,4744258512,0⟩,
  ⟨1443,1474,11,.off,2866273658,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 343506 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 343506 47608363089 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148258453807 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67891152536) (y := 80367301271) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234628531135 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86370077328) (y := 148258453807) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117327617717 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60779469693) (y := 56548148024) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178636810695 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61309192978) (y := 117327617717) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413265341830 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234628531135) (y := 178636810695) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 109132248610 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 54659983319) (y := 54472265291) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 164178896715 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 55046648105) (y := 109132248610) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 114893412242 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56240503124) (y := 58652909118) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_343506 (atoms : Atoms) : Ideal.Paid params 98458 343506 107978551975 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 343506)
    (x := 60370188886) (y := 47608363089) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_343506 (atoms : Atoms) : Ideal.Paid params 20670 343506 222871964217 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 343506)
    (x := 114893412242) (y := 107978551975) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_343506 atoms)

private theorem M1996_343506 (atoms : Atoms) : Ideal.Paid params 1996 343506 387050860932 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 343506)
    (x := 164178896715) (y := 222871964217) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_343506 atoms)

private theorem M29_343506 (atoms : Atoms) : Ideal.Paid params 29 343506 800316202762 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 343506)
    (x := 413265341830) (y := 387050860932) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_343506 atoms)

private theorem budget : ticks 199627288921 ≤ params.sharpMainLo - ticks 800316202762 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 199627288921 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 800316202762) (amount := 199627288921)
    valid logRange (M29_343506 atoms) budget

end Ideal.G385
