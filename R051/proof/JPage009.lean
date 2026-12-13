import JInterval
import JQuick009

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs009 : Prop where
  o090 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P008.row0483.ordinary OnePlusTwoGRH.Release.Catalog.P008.row0483.data.ordinaryNum
  l090 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0475.data
  r090 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0490.data
  o091 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P008.row0491.ordinary OnePlusTwoGRH.Release.Catalog.P008.row0491.data.ordinaryNum
  l091 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0491.data
  r091 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0491.data
  o092 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P008.row0492.ordinary OnePlusTwoGRH.Release.Catalog.P008.row0492.data.ordinaryNum
  l092 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0491.data
  r092 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0513.data
  o093 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P008.row0505.ordinary OnePlusTwoGRH.Release.Catalog.P008.row0505.data.ordinaryNum
  l093 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0491.data
  r093 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0513.data
  o094 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P008.row0514.ordinary OnePlusTwoGRH.Release.Catalog.P008.row0514.data.ordinaryNum
  l094 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0513.data
  r094 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0529.data
  o095 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P009.row0530.ordinary OnePlusTwoGRH.Release.Catalog.P009.row0530.data.ordinaryNum
  l095 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0530.data
  r095 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0530.data
  o096 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P009.row0530.ordinary OnePlusTwoGRH.Release.Catalog.P009.row0530.data.ordinaryNum
  l096 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0530.data
  r096 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0547.data
  o097 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P009.row0548.ordinary OnePlusTwoGRH.Release.Catalog.P009.row0548.data.ordinaryNum
  l097 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0547.data
  r097 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0568.data
  o098 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P009.row0559.ordinary OnePlusTwoGRH.Release.Catalog.P009.row0559.data.ordinaryNum
  l098 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0547.data
  r098 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0568.data
  o099 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P009.row0569.ordinary OnePlusTwoGRH.Release.Catalog.P009.row0569.data.ordinaryNum
  l099 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0569.data
  r099 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0569.data

theorem page009 (h : Inputs009) : OnePlusTwoGRH.BGap.Interval 4622487892120766 7666202880000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 4622487892120766 4800000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P008.row0483 OnePlusTwoGRH.Release.Catalog.P007.row0475 OnePlusTwoGRH.Release.Catalog.P008.row0490
      4622487892120766 4799999999999999 4760290929740146 166859 168687 Joined.cell090.2 h.o090 h.l090 h.r090
  have a1 : OnePlusTwoGRH.BGap.Interval 4800000000000000 4828800000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P008.row0491 OnePlusTwoGRH.Release.Catalog.P008.row0491 OnePlusTwoGRH.Release.Catalog.P008.row0491
      4800000000000000 4828799999999999 0 169024 169024 Joined.cell091.2 h.o091 h.l091 h.r091
  have a2 : OnePlusTwoGRH.BGap.Interval 4828800000000000 5219308497622198 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P008.row0492 OnePlusTwoGRH.Release.Catalog.P008.row0491 OnePlusTwoGRH.Release.Catalog.P008.row0513
      4828800000000000 5219308497622197 5219308497622197 169361 173462 Joined.cell092.2 h.o092 h.l092 h.r092
  have a3 : OnePlusTwoGRH.BGap.Interval 5219308497622198 5508010936866553 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P008.row0505 OnePlusTwoGRH.Release.Catalog.P008.row0491 OnePlusTwoGRH.Release.Catalog.P008.row0513
      5219308497622198 5508010936866552 5340507518921487 173809 176604 Joined.cell093.2 h.o093 h.l093 h.r093
  have a4 : OnePlusTwoGRH.BGap.Interval 5508010936866553 6048000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P008.row0514 OnePlusTwoGRH.Release.Catalog.P008.row0513 OnePlusTwoGRH.Release.Catalog.P008.row0529
      5508010936866553 6047999999999999 5982592955752395 176956 182196 Joined.cell094.2 h.o094 h.l094 h.r094
  have a5 : OnePlusTwoGRH.BGap.Interval 6048000000000000 6084288000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P009.row0530 OnePlusTwoGRH.Release.Catalog.P009.row0530 OnePlusTwoGRH.Release.Catalog.P009.row0530
      6048000000000000 6084287999999999 0 182560 182560 Joined.cell095.2 h.o095 h.l095 h.r095
  have a6 : OnePlusTwoGRH.BGap.Interval 6084288000000000 6735586773443702 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P009.row0530 OnePlusTwoGRH.Release.Catalog.P009.row0530 OnePlusTwoGRH.Release.Catalog.P009.row0547
      6084288000000000 6735586773443701 6646911285010430 182560 188854 Joined.cell096.2 h.o096 h.l096 h.r096
  have a7 : OnePlusTwoGRH.BGap.Interval 6735586773443702 7193714923634245 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P009.row0548 OnePlusTwoGRH.Release.Catalog.P009.row0547 OnePlusTwoGRH.Release.Catalog.P009.row0568
      6735586773443702 7193714923634244 7193714923634244 189231 193042 Joined.cell097.2 h.o097 h.l097 h.r097
  have a8 : OnePlusTwoGRH.BGap.Interval 7193714923634245 7620480000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P009.row0559 OnePlusTwoGRH.Release.Catalog.P009.row0547 OnePlusTwoGRH.Release.Catalog.P009.row0568
      7193714923634245 7620479999999999 7424540500014626 193427 196786 Joined.cell098.2 h.o098 h.l098 h.r098
  have a9 : OnePlusTwoGRH.BGap.Interval 7620480000000000 7666202880000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P009.row0569 OnePlusTwoGRH.Release.Catalog.P009.row0569 OnePlusTwoGRH.Release.Catalog.P009.row0569
      7620480000000000 7666202879999999 0 197179 197179 Joined.cell099.2 h.o099 h.l099 h.r099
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
