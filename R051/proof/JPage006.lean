import JInterval
import JQuick006

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs006 : Prop where
  o060 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P004.row0333.ordinary OnePlusTwoGRH.Release.Catalog.P004.row0333.data.ordinaryNum
  l060 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0332.data
  r060 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0345.data
  o061 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P005.row0340.ordinary OnePlusTwoGRH.Release.Catalog.P005.row0340.data.ordinaryNum
  l061 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P004.row0332.data
  r061 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0345.data
  o062 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P005.row0346.ordinary OnePlusTwoGRH.Release.Catalog.P005.row0346.data.ordinaryNum
  l062 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0345.data
  r062 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0356.data
  o063 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P005.row0352.ordinary OnePlusTwoGRH.Release.Catalog.P005.row0352.data.ordinaryNum
  l063 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0345.data
  r063 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0356.data
  o064 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P005.row0357.ordinary OnePlusTwoGRH.Release.Catalog.P005.row0357.data.ordinaryNum
  l064 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0357.data
  r064 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0357.data
  o065 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P005.row0358.ordinary OnePlusTwoGRH.Release.Catalog.P005.row0358.data.ordinaryNum
  l065 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0357.data
  r065 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0371.data
  o066 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P005.row0364.ordinary OnePlusTwoGRH.Release.Catalog.P005.row0364.data.ordinaryNum
  l066 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0357.data
  r066 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0371.data
  o067 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P005.row0372.ordinary OnePlusTwoGRH.Release.Catalog.P005.row0372.data.ordinaryNum
  l067 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0371.data
  r067 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0381.data
  o068 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P005.row0382.ordinary OnePlusTwoGRH.Release.Catalog.P005.row0382.data.ordinaryNum
  l068 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0382.data
  r068 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0382.data
  o069 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P005.row0382.ordinary OnePlusTwoGRH.Release.Catalog.P005.row0382.data.ordinaryNum
  l069 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0382.data
  r069 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0394.data

theorem page006 (h : Inputs006) : OnePlusTwoGRH.BGap.Interval 1011000000000000 1843425820758990 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 1011000000000000 1091463569938614 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P004.row0333 OnePlusTwoGRH.Release.Catalog.P004.row0332 OnePlusTwoGRH.Release.Catalog.P005.row0345
      1011000000000000 1091463569938613 1091463569938613 100732 102961 Joined.cell060.2 h.o060 h.l060 h.r060
  have a1 : OnePlusTwoGRH.BGap.Interval 1091463569938614 1165510467452623 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P005.row0340 OnePlusTwoGRH.Release.Catalog.P004.row0332 OnePlusTwoGRH.Release.Catalog.P005.row0345
      1091463569938614 1165510467452622 1118580515344837 103337 105238 Joined.cell061.2 h.o061 h.l061 h.r061
  have a2 : OnePlusTwoGRH.BGap.Interval 1165510467452623 1244580842783448 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P005.row0346 OnePlusTwoGRH.Release.Catalog.P005.row0345 OnePlusTwoGRH.Release.Catalog.P005.row0356
      1165510467452623 1244580842783447 1244580842783447 105623 107566 Joined.cell062.2 h.o062 h.l062 h.r062
  have a3 : OnePlusTwoGRH.BGap.Interval 1244580842783448 1310000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P005.row0352 OnePlusTwoGRH.Release.Catalog.P005.row0345 OnePlusTwoGRH.Release.Catalog.P005.row0356
      1244580842783448 1309999999999999 1276942519160994 107959 109419 Joined.cell063.2 h.o063 h.l063 h.r063
  have a4 : OnePlusTwoGRH.BGap.Interval 1310000000000000 1324410000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P005.row0357 OnePlusTwoGRH.Release.Catalog.P005.row0357 OnePlusTwoGRH.Release.Catalog.P005.row0357
      1310000000000000 1324409999999999 0 109819 109819 Joined.cell064.2 h.o064 h.l064 h.r064
  have a5 : OnePlusTwoGRH.BGap.Interval 1324410000000000 1414260412086632 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P005.row0358 OnePlusTwoGRH.Release.Catalog.P005.row0357 OnePlusTwoGRH.Release.Catalog.P005.row0371
      1324410000000000 1414260412086631 1414260412086631 110220 112248 Joined.cell065.2 h.o065 h.l065 h.r065
  have a6 : OnePlusTwoGRH.BGap.Interval 1414260412086632 1543613718198929 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P005.row0364 OnePlusTwoGRH.Release.Catalog.P005.row0357 OnePlusTwoGRH.Release.Catalog.P005.row0371
      1414260412086632 1543613718198928 1477096386240448 112658 115571 Joined.cell066.2 h.o066 h.l066 h.r066
  have a7 : OnePlusTwoGRH.BGap.Interval 1543613718198929 1716100000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P005.row0372 OnePlusTwoGRH.Release.Catalog.P005.row0371 OnePlusTwoGRH.Release.Catalog.P005.row0381
      1543613718198929 1716099999999999 1683679526071408 115993 119724 Joined.cell067.2 h.o067 h.l067 h.r067
  have a8 : OnePlusTwoGRH.BGap.Interval 1716100000000000 1736693200000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P005.row0382 OnePlusTwoGRH.Release.Catalog.P005.row0382 OnePlusTwoGRH.Release.Catalog.P005.row0382
      1716100000000000 1736693199999999 0 120201 120201 Joined.cell068.2 h.o068 h.l068 h.r068
  have a9 : OnePlusTwoGRH.BGap.Interval 1736693200000000 1843425820758990 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P005.row0382 OnePlusTwoGRH.Release.Catalog.P005.row0382 OnePlusTwoGRH.Release.Catalog.P006.row0394
      1736693200000000 1843425820758989 1843425820758989 120201 122615 Joined.cell069.2 h.o069 h.l069 h.r069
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
