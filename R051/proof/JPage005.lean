import JInterval
import JQuick005

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs005 : Prop where
  o050 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0286.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0286.data.ordinaryNum
  l050 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0286.data
  r050 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0286.data
  o051 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P003.row0286.ordinary OnePlusTwoGRH.Release.Catalog.P003.row0286.data.ordinaryNum
  l051 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P003.row0286.data
  r051 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0295.data
  o052 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P004.row0296.ordinary OnePlusTwoGRH.Release.Catalog.P004.row0296.data.ordinaryNum
  l052 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0295.data
  r052 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0304.data
  o053 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P004.row0302.ordinary OnePlusTwoGRH.Release.Catalog.P004.row0302.data.ordinaryNum
  l053 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0295.data
  r053 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0304.data
  o054 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P004.row0305.ordinary OnePlusTwoGRH.Release.Catalog.P004.row0305.data.ordinaryNum
  l054 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0305.data
  r054 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0305.data
  o055 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P004.row0305.ordinary OnePlusTwoGRH.Release.Catalog.P004.row0305.data.ordinaryNum
  l055 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0305.data
  r055 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0313.data
  o056 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P004.row0314.ordinary OnePlusTwoGRH.Release.Catalog.P004.row0314.data.ordinaryNum
  l056 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0313.data
  r056 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0323.data
  o057 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P004.row0324.ordinary OnePlusTwoGRH.Release.Catalog.P004.row0324.data.ordinaryNum
  l057 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0324.data
  r057 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0324.data
  o058 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P004.row0324.ordinary OnePlusTwoGRH.Release.Catalog.P004.row0324.data.ordinaryNum
  l058 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0324.data
  r058 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0331.data
  o059 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P004.row0332.ordinary OnePlusTwoGRH.Release.Catalog.P004.row0332.data.ordinaryNum
  l059 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0332.data
  r059 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0332.data

theorem page005 (h : Inputs005) : OnePlusTwoGRH.BGap.Interval 564515000000000 1011000000000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 564515000000000 571853695000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0286 OnePlusTwoGRH.Release.Catalog.P003.row0286 OnePlusTwoGRH.Release.Catalog.P003.row0286
      564515000000000 571853694999999 0 83004 83004 Joined.cell050.2 h.o050 h.l050 h.r050
  have a1 : OnePlusTwoGRH.BGap.Interval 571853695000000 642347354559107 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P003.row0286 OnePlusTwoGRH.Release.Catalog.P003.row0286 OnePlusTwoGRH.Release.Catalog.P004.row0295
      571853695000000 642347354559106 628781385260408 83004 86283 Joined.cell051.2 h.o051 h.l051 h.r051
  have a2 : OnePlusTwoGRH.BGap.Interval 642347354559107 694107300126618 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P004.row0296 OnePlusTwoGRH.Release.Catalog.P004.row0295 OnePlusTwoGRH.Release.Catalog.P004.row0304
      642347354559107 694107300126617 694107300126617 86655 88541 Joined.cell052.2 h.o052 h.l052 h.r052
  have a3 : OnePlusTwoGRH.BGap.Interval 694107300126618 716934050000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P004.row0302 OnePlusTwoGRH.Release.Catalog.P004.row0295 OnePlusTwoGRH.Release.Catalog.P004.row0304
      694107300126618 716934049999999 702626830364944 88923 89501 Joined.cell053.2 h.o053 h.l053 h.r053
  have a4 : OnePlusTwoGRH.BGap.Interval 716934050000000 726254192650000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P004.row0305 OnePlusTwoGRH.Release.Catalog.P004.row0305 OnePlusTwoGRH.Release.Catalog.P004.row0305
      716934050000000 726254192649999 0 89887 89887 Joined.cell054.2 h.o054 h.l054 h.r054
  have a5 : OnePlusTwoGRH.BGap.Interval 726254192650000 805312083208357 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P004.row0305 OnePlusTwoGRH.Release.Catalog.P004.row0305 OnePlusTwoGRH.Release.Catalog.P004.row0313
      726254192650000 805312083208356 794536175613223 89887 93037 Joined.cell055.2 h.o055 h.l055 h.r055
  have a6 : OnePlusTwoGRH.BGap.Interval 805312083208357 910506243500000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P004.row0314 OnePlusTwoGRH.Release.Catalog.P004.row0313 OnePlusTwoGRH.Release.Catalog.P004.row0323
      805312083208357 910506243499999 886907374343260 93439 96924 Joined.cell056.2 h.o056 h.l056 h.r056
  have a7 : OnePlusTwoGRH.BGap.Interval 910506243500000 922342824665500 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P004.row0324 OnePlusTwoGRH.Release.Catalog.P004.row0324 OnePlusTwoGRH.Release.Catalog.P004.row0324
      910506243500000 922342824665499 0 97342 97342 Joined.cell057.2 h.o057 h.l057 h.r057
  have a8 : OnePlusTwoGRH.BGap.Interval 922342824665500 1000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P004.row0324 OnePlusTwoGRH.Release.Catalog.P004.row0324 OnePlusTwoGRH.Release.Catalog.P004.row0331
      922342824665500 999999999999999 995428470690016 97342 100000 Joined.cell058.2 h.o058 h.l058 h.r058
  have a9 : OnePlusTwoGRH.BGap.Interval 1000000000000000 1011000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P004.row0332 OnePlusTwoGRH.Release.Catalog.P004.row0332 OnePlusTwoGRH.Release.Catalog.P004.row0332
      1000000000000000 1010999999999999 0 100366 100366 Joined.cell059.2 h.o059 h.l059 h.r059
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
