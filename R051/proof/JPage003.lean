import JInterval
import JQuick003

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs003 : Prop where
  o030 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0195.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0195.data.ordinaryNum
  l030 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0195.data
  r030 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0199.data
  o031 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0200.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0200.data.ordinaryNum
  l031 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0199.data
  r031 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0206.data
  o032 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0207.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0207.data.ordinaryNum
  l032 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0207.data
  r032 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0207.data
  o033 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0207.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0207.data.ordinaryNum
  l033 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0207.data
  r033 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0212.data
  o034 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0213.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0213.data.ordinaryNum
  l034 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0212.data
  r034 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0218.data
  o035 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0219.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0219.data.ordinaryNum
  l035 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0219.data
  r035 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0219.data
  o036 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0219.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0219.data.ordinaryNum
  l036 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0219.data
  r036 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0224.data
  o037 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0225.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0225.data.ordinaryNum
  l037 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0224.data
  r037 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0230.data
  o038 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0231.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0231.data.ordinaryNum
  l038 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0231.data
  r038 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0231.data
  o039 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0232.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0232.data.ordinaryNum
  l039 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0231.data
  r039 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0239.data

theorem page003 (h : Inputs003) : OnePlusTwoGRH.BGap.Interval 102500000000000 293812123102873 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 102500000000000 113140821289062 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0195 OnePlusTwoGRH.Release.Catalog.P002.row0195 OnePlusTwoGRH.Release.Catalog.P002.row0199
      102500000000000 113140821289061 112059759280317 46800 48366 Joined.cell030.2 h.o030 h.l030 h.r030
  have a1 : OnePlusTwoGRH.BGap.Interval 113140821289062 133000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0200 OnePlusTwoGRH.Release.Catalog.P002.row0199 OnePlusTwoGRH.Release.Catalog.P002.row0206
      113140821289062 132999999999999 126875008626649 48766 51045 Joined.cell031.2 h.o031 h.l031 h.r031
  have a2 : OnePlusTwoGRH.BGap.Interval 133000000000000 136325000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0207 OnePlusTwoGRH.Release.Catalog.P002.row0207 OnePlusTwoGRH.Release.Catalog.P002.row0207
      133000000000000 136324999999999 0 51467 51467 Joined.cell032.2 h.o032 h.l032 h.r032
  have a3 : OnePlusTwoGRH.BGap.Interval 136325000000000 154239224622314 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0207 OnePlusTwoGRH.Release.Catalog.P002.row0207 OnePlusTwoGRH.Release.Catalog.P002.row0212
      136325000000000 154239224622313 149923977949470 51467 53629 Joined.cell033.2 h.o033 h.l033 h.r033
  have a4 : OnePlusTwoGRH.BGap.Interval 154239224622314 176890000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0213 OnePlusTwoGRH.Release.Catalog.P002.row0212 OnePlusTwoGRH.Release.Catalog.P002.row0218
      154239224622314 176889999999999 170851384333759 54073 56136 Joined.cell034.2 h.o034 h.l034 h.r034
  have a5 : OnePlusTwoGRH.BGap.Interval 176890000000000 181312250000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0219 OnePlusTwoGRH.Release.Catalog.P002.row0219 OnePlusTwoGRH.Release.Catalog.P002.row0219
      176890000000000 181312249999999 0 56600 56600 Joined.cell035.2 h.o035 h.l035 h.r035
  have a6 : OnePlusTwoGRH.BGap.Interval 181312250000000 205138168747677 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0219 OnePlusTwoGRH.Release.Catalog.P002.row0219 OnePlusTwoGRH.Release.Catalog.P002.row0224
      181312250000000 205138168747676 200339384312397 56600 58977 Joined.cell036.2 h.o036 h.l036 h.r036
  have a7 : OnePlusTwoGRH.BGap.Interval 205138168747677 235263700000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0225 OnePlusTwoGRH.Release.Catalog.P002.row0224 OnePlusTwoGRH.Release.Catalog.P002.row0230
      205138168747677 235263699999999 227397161597681 59465 61734 Joined.cell037.2 h.o037 h.l037 h.r037
  have a8 : OnePlusTwoGRH.BGap.Interval 235263700000000 241145292500000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0231 OnePlusTwoGRH.Release.Catalog.P002.row0231 OnePlusTwoGRH.Release.Catalog.P002.row0231
      235263700000000 241145292499999 0 62244 62244 Joined.cell038.2 h.o038 h.l038 h.r038
  have a9 : OnePlusTwoGRH.BGap.Interval 241145292500000 293812123102873 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0232 OnePlusTwoGRH.Release.Catalog.P002.row0231 OnePlusTwoGRH.Release.Catalog.P002.row0239
      241145292500000 293812123102872 274280298817702 62758 66480 Joined.cell039.2 h.o039 h.l039 h.r039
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
