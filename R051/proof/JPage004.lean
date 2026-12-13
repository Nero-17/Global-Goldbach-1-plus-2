import JInterval
import JQuick004

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs004 : Prop where
  o040 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0232.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0232.data.ordinaryNum
  l040 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0239.data
  r040 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0242.data
  o041 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0243.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0243.data.ordinaryNum
  l041 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0243.data
  r041 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0243.data
  o042 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0243.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0243.data.ordinaryNum
  l042 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0243.data
  r042 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0247.data
  o043 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0248.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0248.data.ordinaryNum
  l043 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0248.data
  r043 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0248.data
  o044 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0248.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0248.data.ordinaryNum
  l044 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0248.data
  r044 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0257.data
  o045 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0258.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0258.data.ordinaryNum
  l045 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0257.data
  r045 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0266.data
  o046 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0263.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0263.data.ordinaryNum
  l046 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0257.data
  r046 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0266.data
  o047 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0267.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0267.data.ordinaryNum
  l047 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0267.data
  r047 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0267.data
  o048 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0268.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0268.data.ordinaryNum
  l048 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0267.data
  r048 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0278.data
  o049 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0279.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0279.data.ordinaryNum
  l049 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0278.data
  r049 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0285.data

theorem page004 (h : Inputs004) : OnePlusTwoGRH.BGap.Interval 293812123102873 564515000000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 293812123102873 312900721000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0232 OnePlusTwoGRH.Release.Catalog.P002.row0239 OnePlusTwoGRH.Release.Catalog.P003.row0242
      293812123102873 312900720999999 312900720999999 62758 67890 Joined.cell040.2 h.o040 h.l040 h.r040
  have a1 : OnePlusTwoGRH.BGap.Interval 312900721000000 320723239025000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0243 OnePlusTwoGRH.Release.Catalog.P003.row0243 OnePlusTwoGRH.Release.Catalog.P003.row0243
      312900721000000 320723239024999 0 68451 68451 Joined.cell041.2 h.o041 h.l041 h.r041
  have a2 : OnePlusTwoGRH.BGap.Interval 320723239025000 350000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0243 OnePlusTwoGRH.Release.Catalog.P003.row0243 OnePlusTwoGRH.Release.Catalog.P003.row0247
      320723239025000 349999999999999 346961447071524 68451 70473 Joined.cell042.2 h.o042 h.l042 h.r042
  have a3 : OnePlusTwoGRH.BGap.Interval 350000000000000 354550000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0248 OnePlusTwoGRH.Release.Catalog.P003.row0248 OnePlusTwoGRH.Release.Catalog.P003.row0248
      350000000000000 354549999999999 0 70778 70778 Joined.cell043.2 h.o043 h.l043 h.r043
  have a4 : OnePlusTwoGRH.BGap.Interval 354550000000000 398256156338959 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0248 OnePlusTwoGRH.Release.Catalog.P003.row0248 OnePlusTwoGRH.Release.Catalog.P003.row0257
      354550000000000 398256156338958 390030538307320 70778 73574 Joined.cell044.2 h.o044 h.l044 h.r044
  have a5 : OnePlusTwoGRH.BGap.Interval 398256156338959 424824666113796 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0258 OnePlusTwoGRH.Release.Catalog.P003.row0257 OnePlusTwoGRH.Release.Catalog.P003.row0266
      398256156338959 424824666113795 424824666113795 73891 75175 Joined.cell045.2 h.o045 h.l045 h.r045
  have a6 : OnePlusTwoGRH.BGap.Interval 424824666113796 444500000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0263 OnePlusTwoGRH.Release.Catalog.P003.row0257 OnePlusTwoGRH.Release.Catalog.P003.row0266
      424824666113796 444499999999999 435843351848565 75499 76318 Joined.cell046.2 h.o046 h.l046 h.r046
  have a7 : OnePlusTwoGRH.BGap.Interval 444500000000000 450278500000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0267 OnePlusTwoGRH.Release.Catalog.P003.row0267 OnePlusTwoGRH.Release.Catalog.P003.row0267
      444500000000000 450278499999999 0 76647 76647 Joined.cell047.2 h.o047 h.l047 h.r047
  have a8 : OnePlusTwoGRH.BGap.Interval 450278500000000 519021214551625 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0268 OnePlusTwoGRH.Release.Catalog.P003.row0267 OnePlusTwoGRH.Release.Catalog.P003.row0278
      450278500000000 519021214551624 501460588227706 76978 80365 Joined.cell048.2 h.o048 h.l048 h.r048
  have a9 : OnePlusTwoGRH.BGap.Interval 519021214551625 564515000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0279 OnePlusTwoGRH.Release.Catalog.P003.row0278 OnePlusTwoGRH.Release.Catalog.P003.row0285
      519021214551625 564514999999999 557976952577301 80711 82647 Joined.cell049.2 h.o049 h.l049 h.r049
  have s1 := OnePlusTwoGRH.BGap.join a0 a1 (by decide +kernel)
  have s2 := OnePlusTwoGRH.BGap.join s1 a2 (by decide +kernel)
  have s3 := OnePlusTwoGRH.BGap.join s2 a3 (by decide +kernel)
  have s4 := OnePlusTwoGRH.BGap.join s3 a4 (by decide +kernel)
  have s5 := OnePlusTwoGRH.BGap.join s4 a5 (by decide +kernel)
  have s6 := OnePlusTwoGRH.BGap.join s5 a6 (by decide +kernel)
  have s7 := OnePlusTwoGRH.BGap.join s6 a7 (by decide +kernel)
  have s8 := OnePlusTwoGRH.BGap.join s7 a8 (by decide +kernel)
  have s9 := OnePlusTwoGRH.BGap.join s8 a9 (by decide +kernel)
  exact s9

end Ideal51
