import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G471 and Blocks.VerifiedGroups.V471. -/
namespace Ideal.G471

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨7620480000000000,7666202880000000,29,470096⟩
def heads : Array DesignQuote := #[
  ⟨1,4,5183916084663825800,1729724668472158086,6501587464503187487674792⟩,
  ⟨1,5,10043138680876455353,2739865715020859330,6039464826094872690756731⟩,
  ⟨2,5,12926438177450101798,3098522536042645389,5927917982341141532879957⟩,
  ⟨2,6,23555832998553799129,4868255599897771698,5578338141648644779176855⟩,
  ⟨2,7,37989767479169366005,7142775439542263038,5297479124340143113808551⟩,
  ⟨2,8,56863898555064703516,9964257249335341232,5089415287533264704067621⟩,
  ⟨3,8,85793014796173845756,12993528202224230749,5021796049592183898000816⟩,
  ⟨4,8,126956248916408455004,16759803152932965162,5005687248766005866205165⟩,
  ⟨5,8,172244338511648894893,20408537857588577801,5000933832128773004363825⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17884329130,635621441⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16693778532,557332562⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13915871953,394844401⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12526949012,323325286⟩,
  ⟨22,24,8,.progression 5,11931703601,294899161⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10896506958,248679334⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86303841371 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9642352209,198189611⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8647702621,162468894⟩,
  ⟨35,66,8,.progression 5,8362682202,152980705⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 5,7604589872,129174367⟩,
  ⟨70,72,8,.progression 4,7169991054,116434215⟩,
  ⟨72,75,8,.progression 4,6972942221,110732881⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6438528788,96013462⟩,
  ⟨79,80,7,.progression 4,6126347758,87978820⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 4,5708416890,77815004⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67805341574 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5234542943,66692145⟩,
  ⟨84,85,7,.progression 3,9955856351,122062627⟩,
  ⟨85,86,7,.progression 3,9400636397,110431630⟩,
  ⟨86,87,7,.progression 3,4491338384,51056666⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 2,7865786233,80464441⟩,
  ⟨90,91,7,.progression 1,3702347921,36126540⟩,
  ⟨91,92,7,.progression 1,3648217643,35183938⟩,
  ⟨92,93,7,.progression 1,6762673655,61563863⟩,
  ⟨93,94,7,.progression 1,3230566590,28440791⟩,
  ⟨94,95,7,.progression 1,3112065004,26679761⟩,
  ⟨95,96,7,.progression 1,5968901267,49716897⟩,
  ⟨96,97,7,.progression 0,5636725893,45000741⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10411347958,78184407⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80212610686 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2405703384,17046197⟩,
  ⟨129,130,7,.progression 0,6732691885,45467473⟩,
  ⟨130,131,7,.progression 0,6413271394,41939646⟩,
  ⟨131,132,7,.progression 12,2024787986,12777581⟩,
  ⟨132,133,7,.progression 12,3911091581,24020019⟩,
  ⟨133,134,6,.progression 12,5602584512,33225216⟩,
  ⟨134,135,6,.progression 12,3607198936,20844077⟩,
  ⟨135,136,6,.progression 12,1735962211,9756475⟩,
  ⟨136,137,6,.progression 12,6526160551,35142385⟩,
  ⟨137,138,6,.progression 12,1538562003,7970791⟩,
  ⟨138,139,6,.progression 12,4438512929,22437231⟩,
  ⟨139,140,6,.progression 12,4251021033,20941559⟩,
  ⟨140,141,6,.progression 12,4043434471,19364629⟩,
  ⟨141,142,6,.progression 12,3868166042,18097220⟩,
  ⟨142,143,6,.progression 12,3678390817,16791947⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61123362181 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 12,4680703754,20926859⟩,
  ⟨144,145,6,.progression 12,5563027872,24372706⟩,
  ⟨145,146,6,.progression 11,3159541808,13458319⟩,
  ⟨146,147,6,.progression 11,3048593431,12702745⟩,
  ⟨147,148,6,.progression 11,2908504698,11788126⟩,
  ⟨148,149,6,.progression 11,2767938984,10916342⟩,
  ⟨149,150,6,.progression 11,4427487044,17095104⟩,
  ⟨150,151,6,.progression 11,5056964924,19071808⟩,
  ⟨151,152,6,.progression 11,3998008907,14740568⟩,
  ⟨152,153,6,.progression 11,3836933727,13923710⟩,
  ⟨153,154,6,.progression 11,2923213350,10432630⟩,
  ⟨154,155,6,.progression 11,4173262450,14681208⟩,
  ⟨155,156,6,.progression 11,2673801851,9315236⟩,
  ⟨156,157,6,.progression 11,4432721896,15283671⟩,
  ⟨157,158,6,.progression 11,3031231392,10389012⟩,
  ⟨158,159,6,.progression 11,3491561458,11922732⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60404518322 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3323303689,11279834⟩,
  ⟨160,161,6,.progression 10,3697106188,12329172⟩,
  ⟨161,162,6,.progression 10,4530826676,14877603⟩,
  ⟨162,163,6,.progression 10,3835867989,12430489⟩,
  ⟨163,192,6,.progression 10,2754688322,8841703⟩,
  ⟨192,193,6,.progression 10,3499714659,11141969⟩,
  ⟨193,194,6,.progression 10,3346980097,10601151⟩,
  ⟨194,195,6,.progression 10,3625631185,11454077⟩,
  ⟨195,196,5,.progression 10,2290274544,7234500⟩,
  ⟨196,197,5,.progression 10,5083896067,16109863⟩,
  ⟨197,198,5,.progression 10,3116295108,9931706⟩,
  ⟨198,199,5,.progression 10,4303410800,13823278⟩,
  ⟨199,200,5,.progression 10,3146212106,10225113⟩,
  ⟨200,201,5,.progression 10,3014883317,9917503⟩,
  ⟨201,202,5,.progression 10,3162801619,10570027⟩,
  ⟨202,256,5,.progression 10,3024055448,10281981⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 55936997783 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3939620611,13661728⟩,
  ⟨257,258,5,.progression 10,2770064213,9800443⟩,
  ⟨258,260,5,.progression 10,3593912250,13050011⟩,
  ⟨260,261,5,.progression 10,3889874513,14498232⟩,
  ⟨261,262,5,.progression 10,2843872244,10893217⟩,
  ⟨262,264,5,.progression 10,2922952906,11539439⟩,
  ⟨264,265,5,.progression 10,4597988760,18698901⟩,
  ⟨265,266,5,.progression 10,2860025145,12033282⟩,
  ⟨266,267,5,.progression 10,3281566201,14279813⟩,
  ⟨267,269,5,.progression 10,2612470198,11781745⟩,
  ⟨269,270,5,.progression 10,3509840756,16365370⟩,
  ⟨270,271,5,.progression 10,3508263818,17012594⟩,
  ⟨271,273,5,.progression 10,3366598046,16914504⟩,
  ⟨273,274,5,.progression 10,3507653928,18352512⟩,
  ⟨274,275,5,.progression 10,3217538603,17513812⟩,
  ⟨275,277,5,.progression 10,3219162907,18215969⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 53876016671 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,5,.progression 10,3208215312,18925131⟩,
  ⟨278,279,5,.progression 10,3197804659,19646333⟩,
  ⟨279,281,4,.progression 10,3526840429,22641047⟩,
  ⟨281,282,4,.progression 10,2930328003,19611605⟩,
  ⟨282,283,4,.progression 10,3447414260,24136561⟩,
  ⟨283,284,4,.progression 10,3200462543,23392767⟩,
  ⟨284,286,4,.progression 10,3268565168,24923101⟩,
  ⟨286,287,4,.progression 10,3597937151,28738019⟩,
  ⟨287,288,4,.progression 10,3079104716,25757488⟩,
  ⟨288,290,4,.progression 10,3474332926,30362299⟩,
  ⟨290,291,4,.progression 9,2749726494,25087275⟩,
  ⟨291,320,4,.progression 9,3674826496,34966271⟩,
  ⟨320,322,4,.progression 9,3060925235,30417654⟩,
  ⟨322,323,3,.progression 9,3082138708,31964233⟩,
  ⟨323,325,3,.progression 9,3651696606,39624005⟩,
  ⟨325,326,3,.geometry,3553768731,38933551⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 53143214777 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3340109657,34679517⟩,
  ⟨327,328,3,.geometry,3139931702,30901280⟩,
  ⟨328,330,3,.geometry,3187942677,29735521⟩,
  ⟨330,331,3,.geometry,3222971275,28432187⟩,
  ⟨331,332,3,.geometry,3141803166,26203415⟩,
  ⟨332,334,3,.geometry,3586617888,28322287⟩,
  ⟨334,335,2,.geometry,3338187896,24962418⟩,
  ⟨335,336,2,.geometry,3241203256,22976745⟩,
  ⟨336,340,2,.geometry,3145679464,21123913⟩,
  ⟨340,341,2,.geometry,3581234118,22813243⟩,
  ⟨341,345,2,.geometry,3428787007,20694627⟩,
  ⟨345,349,2,.geometry,3081089793,17597869⟩,
  ⟨349,352,2,.geometry,3337599154,18071718⟩,
  ⟨352,384,1,.geometry,3381665031,17365706⟩,
  ⟨384,389,1,.geometry,3091083005,14998861⟩,
  ⟨389,394,1,.geometry,3404283387,15680191⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 53024747974 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3450394494,15019966⟩,
  ⟨398,402,1,.geometry,3461466841,14264134⟩,
  ⟨402,407,1,.geometry,3404946400,13266119⟩,
  ⟨407,411,1,.geometry,3155763765,11652033⟩,
  ⟨411,418,1,.geometry,3379305272,11789217⟩,
  ⟨418,452,1,.geometry,3219842114,10634967⟩,
  ⟨452,458,1,.geometry,3565893989,11122159⟩,
  ⟨458,463,1,.geometry,3230174465,9514774⟩,
  ⟨463,470,0,.geometry,3304505237,9217558⟩,
  ⟨470,475,0,.geometry,3714803610,9807807⟩,
  ⟨475,482,0,.geometry,3345977452,8365851⟩,
  ⟨482,516,0,.geometry,3406668694,8059245⟩,
  ⟨516,522,0,.geometry,3324944127,7451383⟩,
  ⟨522,528,0,.geometry,3356147065,7120592⟩,
  ⟨528,533,0,.geometry,3698170477,7415570⟩,
  ⟨533,540,0,.geometry,3255671104,6173342⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 54435549823 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3338808038,5988539⟩,
  ⟨546,581,0,.geometry,3504246625,5939444⟩,
  ⟨581,589,0,.geometry,3516109260,5630296⟩,
  ⟨589,596,0,.geometry,3449333236,5215000⟩,
  ⟨596,604,0,.geometry,3593607937,5128448⟩,
  ⟨604,611,0,.geometry,3550663966,4786478⟩,
  ⟨611,647,12,.geometry,3423625731,4351862⟩,
  ⟨647,654,12,.geometry,3490429914,4203932⟩,
  ⟨654,662,12,.geometry,3440509431,3926373⟩,
  ⟨662,674,12,.geometry,3659822573,3952528⟩,
  ⟨674,716,12,.geometry,3528939909,3605502⟩,
  ⟨716,728,12,.geometry,3622798882,3500472⟩,
  ⟨728,769,12,.geometry,3565825069,3259818⟩,
  ⟨769,782,12,.geometry,3525479521,3045565⟩,
  ⟨782,795,12,.geometry,3687923326,3011258⟩,
  ⟨795,837,12,.geometry,3585980880,2767549⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 56552417362 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3613968703,2634124⟩,
  ⟨852,866,12,.geometry,3634563733,2500060⟩,
  ⟨866,910,12,.geometry,3634443596,2359155⟩,
  ⟨910,924,12,.geometry,3637994817,2227701⟩,
  ⟨924,968,12,.geometry,3775955889,2180859⟩,
  ⟨968,981,12,.geometry,3723722436,2026486⟩,
  ⟨981,1024,12,.geometry,3799574825,1947606⟩,
  ⟨1024,1037,12,.geometry,3699926378,1787067⟩,
  ⟨1037,1051,12,.geometry,3913754882,1778405⟩,
  ⟨1051,1097,12,.geometry,3779637269,1616118⟩,
  ⟨1097,1155,12,.geometry,3785622945,1522549⟩,
  ⟨1155,1182,12,.geometry,3948844770,1491761⟩,
  ⟨1182,1238,12,.geometry,3948245475,1401268⟩,
  ⟨1238,1291,12,.geometry,4013977360,1338251⟩,
  ⟨1291,1298,12,.geometry,931079047,298125⟩,
  ⟨1298,1345,12,.off,3053963774,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 56922385434 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,12,.off,4152525177,0⟩,
  ⟨1372,1377,12,.off,4106744878,0⟩,
  ⟨1377,1410,11,.off,4103215084,0⟩,
  ⟨1410,1415,11,.off,4223989502,0⟩,
  ⟨1415,1420,11,.off,4140908142,0⟩,
  ⟨1420,1425,11,.off,4276939867,0⟩,
  ⟨1425,1429,11,.off,4204840849,0⟩,
  ⟨1429,1433,11,.off,4223412836,0⟩,
  ⟨1433,1439,11,.off,4392858794,0⟩,
  ⟨1439,1443,11,.off,4438873891,0⟩,
  ⟨1443,1476,11,.off,4416216054,0⟩,
  ⟨1476,1480,11,.off,4438635773,0⟩,
  ⟨1480,1485,11,.off,4427326600,0⟩,
  ⟨1485,1490,11,.off,4501520706,0⟩,
  ⟨1490,1495,11,.off,4632668119,0⟩,
  ⟨1495,1499,11,.off,4680411585,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 446767 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 446767 69361087857 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1499,1539,11,.off,4639726773,0⟩,
  ⟨1539,1540,11,.off,202575929,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 470096 446767 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 446767 470096 4842302702 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148017952260 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67805341574) (y := 80212610686) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234321793631 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86303841371) (y := 148017952260) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M200_919 (atoms : Atoms) : Ideal.Paid params 200 919 121527880503 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 919)
    (x := 61123362181) (y := 60404518322) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M919_4345 (atoms : Atoms) : Ideal.Paid params 919 4345 109813014454 [] :=
  Ideal.Paid.append (o := params) (a := 919) (b := 1996) (c := 4345)
    (x := 55936997783) (y := 53876016671) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M200_4345 (atoms : Atoms) : Ideal.Paid params 200 4345 231340894957 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 919) (c := 4345)
    (x := 121527880503) (y := 109813014454) (xs := []) (ys := [])
    (by decide) (by decide) (M200_919 atoms) (M919_4345 atoms)

private theorem M29_4345 (atoms : Atoms) : Ideal.Paid params 29 4345 465662688588 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 4345)
    (x := 234321793631) (y := 231340894957) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_4345 atoms)

private theorem M9475_45110 (atoms : Atoms) : Ideal.Paid params 9475 45110 107460297797 [] :=
  Ideal.Paid.append (o := params) (a := 9475) (b := 20670) (c := 45110)
    (x := 53024747974) (y := 54435549823) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M4345_45110 (atoms : Atoms) : Ideal.Paid params 4345 45110 160603512574 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 45110)
    (x := 53143214777) (y := 107460297797) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M9475_45110 atoms)

private theorem M45110_204675 (atoms : Atoms) : Ideal.Paid params 45110 204675 113474802796 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 98458) (c := 204675)
    (x := 56552417362) (y := 56922385434) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M204675_470096 (atoms : Atoms) : Ideal.Paid params 204675 470096 74203390559 [] :=
  Ideal.Paid.append (o := params) (a := 204675) (b := 446767) (c := 470096)
    (x := 69361087857) (y := 4842302702) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M45110_470096 (atoms : Atoms) : Ideal.Paid params 45110 470096 187678193355 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 204675) (c := 470096)
    (x := 113474802796) (y := 74203390559) (xs := []) (ys := [])
    (by decide) (by decide) (M45110_204675 atoms) (M204675_470096 atoms)

private theorem M4345_470096 (atoms : Atoms) : Ideal.Paid params 4345 470096 348281705929 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 45110) (c := 470096)
    (x := 160603512574) (y := 187678193355) (xs := []) (ys := [])
    (by decide) (by decide) (M4345_45110 atoms) (M45110_470096 atoms)

private theorem M29_470096 (atoms : Atoms) : Ideal.Paid params 29 470096 813944394517 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 4345) (c := 470096)
    (x := 465662688588) (y := 348281705929) (xs := []) (ys := [])
    (by decide) (by decide) (M29_4345 atoms) (M4345_470096 atoms)

private theorem budget : ticks 186011553666 ≤ params.sharpMainLo - ticks 813944394517 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 186011553666 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 813944394517) (amount := 186011553666)
    valid logRange (M29_470096 atoms) budget

end Ideal.G471
