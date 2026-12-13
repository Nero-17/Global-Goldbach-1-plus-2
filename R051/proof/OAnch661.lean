import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G661 and Blocks.VerifiedGroups.V661. -/
namespace Ideal.G661

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2858371882135883088,2926972807307144282,59,5632742⟩
def heads : Array DesignQuote := #[
  ⟨1,4,323430303293378755,107919533164428581,7856166568825064866164368⟩,
  ⟨1,5,626602640705111149,170943407518983330,7297762572511518588912489⟩,
  ⟨2,5,806494988609068481,193320423581948836,7162975400987559142679277⟩,
  ⟨2,6,1469674878416909484,303736127050869613,6740562033086579092430550⟩,
  ⟨2,7,2370224228674841747,445646064361574912,6401187190499466915307640⟩,
  ⟨2,8,3547802368698980079,621681594925956893,6149774105952341259914847⟩,
  ⟨2,9,5042462462725785394,833769163524465047,5969114908869149325892386⟩,
  ⟨2,10,6828173673624978825,1080085004722508428,5812878071969554218247942⟩,
  ⟨2,11,8957831554959861063,1363040328141776738,5692308362995412541370421⟩,
  ⟨2,12,11423292571959847330,1681969158825129982,5591016366250325716800288⟩,
  ⟨2,13,14212720004295832572,2036294685535024544,5500737004777363613550327⟩,
  ⟨2,14,17353833712157039381,2426995644250090439,5423689941567869532659718⟩,
  ⟨3,13,23779597632793130985,2968305264677922232,5316884007763149126525375⟩,
  ⟨3,14,29304696218136265036,3578832828593353373,5221283594226364850625362⟩,
  ⟨3,15,35517986657179002395,4251178855261811101,5140336443120233284462793⟩,
  ⟨4,15,63708028491269141341,6630391484431855457,5068122548062448273031702⟩,
  ⟨5,15,113185502334825103152,10350548884164460527,5032922796392594893647885⟩,
  ⟨6,15,199755500403435627934,16155270948558747110,5016754314855526955837816⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8676025752,157203171⟩,
  ⟨35,66,17,.progression 14,8390088314,147579896⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7629555245,123423605⟩,
  ⟨70,72,17,.progression 14,7193555686,110577572⟩,
  ⟨72,75,17,.progression 14,6995870620,105029958⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6459738789,90703909⟩,
  ⟨79,80,17,.progression 13,6146864252,82858998⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5728004653,72791709⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 12,5253077296,62177225⟩,
  ⟨84,85,17,.progression 11,9991783687,113322738⟩,
  ⟨85,86,17,.progression 10,9435328676,101939051⟩,
  ⟨86,87,17,.progression 10,4508219491,46842805⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87622563098 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7897061562,73335555⟩,
  ⟨90,91,17,.progression 8,3717471931,32803669⟩,
  ⟨91,92,17,.progression 8,3663220957,31911545⟩,
  ⟨92,93,16,.progression 8,6790105567,55487734⟩,
  ⟨93,94,16,.progression 7,3243431794,25520428⟩,
  ⟨94,95,16,.progression 7,3124260367,23813630⟩,
  ⟨95,96,16,.progression 7,5991847089,44094738⟩,
  ⟨96,97,16,.progression 7,5657788590,39706360⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10448569188,68720561⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2413883425,14872906⟩,
  ⟨129,130,16,.progression 5,6754457977,39307460⟩,
  ⟨130,131,16,.progression 5,6433202527,35940517⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66620816077 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2030780926,10849649⟩,
  ⟨132,133,16,.progression 5,3922277215,20379136⟩,
  ⟨133,134,16,.progression 5,5618680845,28156147⟩,
  ⟨134,135,16,.progression 5,3617627444,17647081⟩,
  ⟨135,136,16,.progression 4,1741016150,8227339⟩,
  ⟨136,137,16,.progression 4,6545383106,29419163⟩,
  ⟨137,138,16,.progression 4,1543145645,6621896⟩,
  ⟨138,139,16,.progression 4,4451839129,18537748⟩,
  ⟨139,140,16,.progression 4,4263896362,17190333⟩,
  ⟨140,141,16,.progression 3,4055808809,15707772⟩,
  ⟨141,142,16,.progression 3,3880115640,14498650⟩,
  ⟨142,143,16,.progression 3,3689878666,13251539⟩,
  ⟨143,144,16,.progression 3,4695473823,16269081⟩,
  ⟨144,145,16,.progression 2,5580783644,18620705⟩,
  ⟨145,146,16,.progression 2,3169755268,10099765⟩,
  ⟨146,147,15,.progression 2,3057776525,9463854⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62119179055 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 2,2916301554,8693375⟩,
  ⟨148,149,15,.progression 1,2774340104,7950719⟩,
  ⟨149,150,15,.progression 1,4436304991,12304656⟩,
  ⟨150,151,15,.progression 1,5064987125,13521216⟩,
  ⟨151,152,15,.progression 1,4002524630,10271348⟩,
  ⟨152,153,15,.progression 1,3839826000,9563857⟩,
  ⟨153,154,15,.progression 0,2924046531,7037119⟩,
  ⟨154,155,15,.progression 0,4172361932,9644581⟩,
  ⟨155,156,15,.progression 0,2672095168,5983797⟩,
  ⟨156,157,15,.progression 0,4427207863,9506960⟩,
  ⟨157,158,15,.progression 0,3025900906,6288390⟩,
  ⟨158,159,15,.progression 0,3483653402,7026379⟩,
  ⟨159,160,15,.progression 0,3313643788,6455398⟩,
  ⟨160,161,15,.progression 0,3683950254,6950655⟩,
  ⟨161,162,15,.progression 21,4511566687,8211662⟩,
  ⟨162,163,15,.progression 21,3816717045,6679686⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59201517778 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2739020927,4633068⟩,
  ⟨192,193,15,.progression 21,3476964243,5669024⟩,
  ⟨193,194,15,.progression 21,3322577389,5242259⟩,
  ⟨194,195,15,.progression 21,3596656933,5523421⟩,
  ⟨195,196,15,.progression 21,2270668403,3362484⟩,
  ⟨196,197,15,.progression 21,5038996751,7228208⟩,
  ⟨197,198,15,.progression 21,3087919580,4304150⟩,
  ⟨198,199,14,.progression 21,4262250341,5792586⟩,
  ⟨199,200,14,.progression 21,3112598435,4121512⟩,
  ⟨200,201,14,.progression 21,2979694986,3867284⟩,
  ⟨201,202,14,.progression 21,3122238573,3970964⟩,
  ⟨202,256,14,.progression 20,2981801164,3707856⟩,
  ⟨256,257,14,.progression 20,3879737655,4682592⟩,
  ⟨257,258,14,.progression 20,2724673977,3203627⟩,
  ⟨258,260,14,.progression 20,3529718885,4031081⟩,
  ⟨260,261,14,.progression 20,3814802936,4248698⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54013909992 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2784792525,3031966⟩,
  ⟨262,264,14,.progression 20,2857522664,3044848⟩,
  ⟨264,265,14,.progression 20,4487828826,4696300⟩,
  ⟨265,266,14,.progression 20,2786347294,2865288⟩,
  ⟨266,267,14,.progression 20,3191137275,3235022⟩,
  ⟨267,269,14,.progression 20,2535455358,2539171⟩,
  ⟨269,270,14,.progression 20,3399991408,3374916⟩,
  ⟨270,271,14,.progression 20,3390833987,3340419⟩,
  ⟨271,273,14,.progression 20,3247167352,3184934⟩,
  ⟨273,274,14,.progression 19,3375001785,3276159⟩,
  ⟨274,275,14,.progression 19,3088318726,2944870⟩,
  ⟨275,277,14,.progression 19,3082281643,2895050⟩,
  ⟨277,278,14,.progression 19,3063452148,2838436⟩,
  ⟨278,279,14,.progression 19,3045132372,2791124⟩,
  ⟨279,281,14,.progression 19,3349854160,3043270⟩,
  ⟨281,282,14,.progression 19,2780361229,2511435⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50515091960 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3267131691,2940264⟩,
  ⟨283,284,14,.progression 19,3029549554,2723433⟩,
  ⟨284,286,14,.progression 19,3090319790,2781281⟩,
  ⟨286,287,14,.progression 19,3397088357,3068972⟩,
  ⟨287,288,14,.progression 19,2903094610,2639327⟩,
  ⟨288,290,13,.progression 19,3269429407,2998627⟩,
  ⟨290,291,13,.progression 19,2581813971,2394655⟩,
  ⟨291,320,13,.progression 19,3442266292,3236621⟩,
  ⟨320,322,13,.progression 19,2859941708,2733233⟩,
  ⟨322,323,13,.progression 19,2878242801,2798430⟩,
  ⟨323,325,12,.progression 19,3408502082,3381737⟩,
  ⟨325,326,12,.progression 19,3313320075,3367307⟩,
  ⟨326,327,11,.progression 19,3108546917,3239065⟩,
  ⟨327,328,11,.progression 19,2916026211,3120717⟩,
  ⟨328,330,11,.progression 19,2954059896,3251737⟩,
  ⟨330,331,11,.progression 19,2979383407,3381665⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49446773840 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2895481495,3395557⟩,
  ⟨332,334,10,.progression 19,3294765979,3993623⟩,
  ⟨334,335,10,.progression 19,3059243413,3838490⟩,
  ⟨335,336,10,.progression 19,2968395937,3860778⟩,
  ⟨336,340,10,.progression 19,2878893041,3886661⟩,
  ⟨340,341,9,.progression 19,3273559616,4588484⟩,
  ⟨341,345,9,.progression 19,3129280554,4562198⟩,
  ⟨345,349,9,.progression 19,2807250492,4263072⟩,
  ⟨349,352,9,.progression 19,3035843597,4798009⟩,
  ⟨352,384,8,.progression 19,3072528707,5057785⟩,
  ⟨384,389,8,.progression 19,2803091120,4825283⟩,
  ⟨389,394,8,.progression 19,3081417064,5528355⟩,
  ⟨394,398,8,.progression 19,3116664809,5849194⟩,
  ⟨398,402,8,.progression 19,3120109083,6118201⟩,
  ⟨402,407,8,.progression 19,3062329409,6280703⟩,
  ⟨407,411,7,.progression 19,2831198439,6063553⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48506962701 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3021250855,6777979⟩,
  ⟨418,452,7,.progression 19,2868726111,6729761⟩,
  ⟨452,458,7,.progression 19,3165124666,7779655⟩,
  ⟨458,463,7,.progression 19,2856018208,7353282⟩,
  ⟨463,470,7,.progression 19,2916792958,7861808⟩,
  ⟨470,475,7,.progression 18,3276655166,9236949⟩,
  ⟨475,482,7,.progression 18,2949195869,8688666⟩,
  ⟨482,516,6,.progression 18,2999389589,9244030⟩,
  ⟨516,522,6,.progression 18,2921447460,9417892⟩,
  ⟨522,528,6,.progression 18,2942533672,9926102⟩,
  ⟨528,533,6,.geometry,3234959039,10416997⟩,
  ⟨533,540,6,.geometry,2841167628,8671981⟩,
  ⟨540,546,6,.geometry,2906638942,8412379⟩,
  ⟨546,581,5,.geometry,3041530379,8343413⟩,
  ⟨581,589,5,.geometry,3039301825,7909138⟩,
  ⟨589,596,5,.geometry,2968786026,7325752⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 48083614177 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3079177804,7204168⟩,
  ⟨604,611,5,.geometry,3028558277,6723786⟩,
  ⟨611,647,5,.geometry,2907341107,6113260⟩,
  ⟨647,654,5,.geometry,2962439505,5905455⟩,
  ⟨654,662,5,.geometry,2918393686,5515555⟩,
  ⟨662,674,5,.geometry,3102522604,5552295⟩,
  ⟨674,716,5,.geometry,2989648126,5064811⟩,
  ⟨716,728,5,.geometry,3067097322,4917271⟩,
  ⟨728,769,4,.geometry,3011781641,4579212⟩,
  ⟨769,782,4,.geometry,2969631312,4278240⟩,
  ⟨782,795,4,.geometry,3097775394,4230048⟩,
  ⟨795,837,4,.geometry,3003431934,3887698⟩,
  ⟨837,852,4,.geometry,3017688081,3700268⟩,
  ⟨852,866,4,.geometry,3025247600,3511942⟩,
  ⟨866,910,4,.geometry,3015219601,3314006⟩,
  ⟨910,924,4,.geometry,3007891068,3129345⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 48281472422 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3110975320,3063543⟩,
  ⟨968,981,4,.geometry,3056637021,2846689⟩,
  ⟨981,1024,3,.geometry,3103245141,2735881⟩,
  ⟨1024,1037,3,.geometry,3002792591,2510365⟩,
  ⟨1037,1051,3,.geometry,3155168438,2498195⟩,
  ⟨1051,1097,3,.geometry,3026258176,2270223⟩,
  ⟨1097,1155,3,.geometry,3009681781,2138782⟩,
  ⟨1155,1182,3,.geometry,3116218666,2095531⟩,
  ⟨1182,1238,3,.geometry,3092197874,1968411⟩,
  ⟨1238,1291,3,.geometry,3119317767,1879886⟩,
  ⟨1291,1345,3,.geometry,3072287100,1751357⟩,
  ⟨1345,1372,2,.geometry,3174187364,1711188⟩,
  ⟨1372,1377,2,.geometry,3103147827,1585190⟩,
  ⟨1377,1410,2,.geometry,3084113381,1494537⟩,
  ⟨1410,1415,2,.geometry,3159617834,1450088⟩,
  ⟨1415,1420,2,.geometry,3082308339,1340891⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49501495377 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3167225968,1304984⟩,
  ⟨1425,1429,2,.geometry,3097363104,1208812⟩,
  ⟨1429,1433,1,.geometry,3093357234,1143037⟩,
  ⟨1433,1439,1,.geometry,3196320294,1118802⟩,
  ⟨1439,1443,1,.geometry,3207883174,1063519⟩,
  ⟨1443,1476,1,.geometry,3168902885,994342⟩,
  ⟨1476,1480,1,.geometry,3161854350,939163⟩,
  ⟨1480,1485,1,.geometry,3129990409,879519⟩,
  ⟨1485,1490,1,.geometry,3158075567,840065⟩,
  ⟨1490,1495,1,.geometry,3223893088,810646⟩,
  ⟨1495,1499,1,.geometry,3230327374,767975⟩,
  ⟨1499,1539,1,.geometry,3175012532,713249⟩,
  ⟨1539,1544,1,.geometry,3249552853,689984⟩,
  ⟨1544,1549,0,.geometry,3258237670,654210⟩,
  ⟨1549,1554,0,.geometry,3257529047,619674⟩,
  ⟨1554,1600,0,.geometry,3233271143,582322⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 51023126995 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3286388946,560521⟩,
  ⟨1605,1610,0,.geometry,3258882420,526233⟩,
  ⟨1610,1615,0,.geometry,3262455627,498347⟩,
  ⟨1615,1666,0,.geometry,3296851830,476446⟩,
  ⟨1666,1671,0,.geometry,3317319785,453386⟩,
  ⟨1671,1676,0,.geometry,3295622035,425787⟩,
  ⟨1676,1729,0,.geometry,3349920085,409101⟩,
  ⟨1729,1734,0,.geometry,3342018327,385605⟩,
  ⟨1734,1739,0,.geometry,3367408105,366919⟩,
  ⟨1739,1795,0,.geometry,3372495492,346961⟩,
  ⟨1795,1800,0,.geometry,3384058946,328550⟩,
  ⟨1800,1856,0,.geometry,3409001790,312171⟩,
  ⟨1856,1861,21,.geometry,3394414847,294218⟩,
  ⟨1861,1920,21,.geometry,3453492368,283446⟩,
  ⟨1920,1925,21,.geometry,3474582488,269891⟩,
  ⟨1925,1985,21,.geometry,3417382807,251261⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 53688484741 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3472183155,241533⟩,
  ⟨1991,2051,21,.geometry,3458790977,227531⟩,
  ⟨2051,2057,21,.geometry,2965907296,185214⟩,
  ⟨2057,2058,21,.off,533969539,0⟩,
  ⟨2058,2122,21,.off,3528825724,0⟩,
  ⟨2122,2180,21,.off,3479383451,0⟩,
  ⟨2180,2184,21,.off,3543185019,0⟩,
  ⟨2184,2244,21,.off,3550681399,0⟩,
  ⟨2244,2306,21,.off,3565193872,0⟩,
  ⟨2306,2369,21,.off,3626271455,0⟩,
  ⟨2369,2433,21,.off,3617453259,0⟩,
  ⟨2433,2497,21,.off,3641058451,0⟩,
  ⟨2497,2561,21,.off,3666303160,0⟩,
  ⟨2561,2625,21,.off,3685324579,0⟩,
  ⟨2625,2689,21,.off,3735497680,0⟩,
  ⟨2689,2754,21,.off,3770795598,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 53841478892 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3805254248,0⟩,
  ⟨2819,2884,21,.off,3845835633,0⟩,
  ⟨2884,3009,21,.off,3855351575,0⟩,
  ⟨3009,3076,21,.off,3915439988,0⟩,
  ⟨3076,3203,21,.off,3983966067,0⟩,
  ⟨3203,3328,21,.off,4012252229,0⟩,
  ⟨3328,3396,21,.off,4043343387,0⟩,
  ⟨3396,3530,20,.off,4107731138,0⟩,
  ⟨3530,3531,20,.off,4109995215,0⟩,
  ⟨3531,3532,20,.off,4170165886,0⟩,
  ⟨3532,3534,20,.off,4167867536,0⟩,
  ⟨3534,3535,20,.off,4226983712,0⟩,
  ⟨3535,3536,20,.off,4249136131,0⟩,
  ⟨3536,3538,20,.off,4305450044,0⟩,
  ⟨3538,3539,20,.off,4333909760,0⟩,
  ⟨3539,3540,20,.off,4106585596,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5632742 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5632742 65239268145 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 128739995132 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66620816077) (y := 62119179055) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216362558230 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87622563098) (y := 128739995132) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113215427770 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59201517778) (y := 54013909992) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 99961865800 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 50515091960) (y := 49446773840) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 213177293570 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113215427770) (y := 99961865800) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 429539851800 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216362558230) (y := 213177293570) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 96590576878 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 48506962701) (y := 48083614177) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 97782967799 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 48281472422) (y := 49501495377) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 194373544677 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 96590576878) (y := 97782967799) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1244660 (atoms : Atoms) : Ideal.Paid params 261220 1244660 104711611736 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1244660)
    (x := 51023126995) (y := 53688484741) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1244660_5632742 (atoms : Atoms) : Ideal.Paid params 1244660 5632742 119080747037 [] :=
  Ideal.Paid.append (o := params) (a := 1244660) (b := 2587549) (c := 5632742)
    (x := 53841478892) (y := 65239268145) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_5632742 (atoms : Atoms) : Ideal.Paid params 261220 5632742 223792358773 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1244660) (c := 5632742)
    (x := 104711611736) (y := 119080747037) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1244660 atoms) (M1244660_5632742 atoms)

private theorem M11515_5632742 (atoms : Atoms) : Ideal.Paid params 11515 5632742 418165903450 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 5632742)
    (x := 194373544677) (y := 223792358773) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_5632742 atoms)

private theorem M59_5632742 (atoms : Atoms) : Ideal.Paid params 59 5632742 847705755250 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 5632742)
    (x := 429539851800) (y := 418165903450) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_5632742 atoms)

private theorem budget : ticks 151634932429 ≤ params.sharpMainLo - ticks 847705755250 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 151634932429 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 847705755250) (amount := 151634932429)
    valid logRange (M59_5632742 atoms) budget

end Ideal.G661
