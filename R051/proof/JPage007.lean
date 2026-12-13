import JInterval
import JQuick007

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs007 : Prop where
  o070 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0388.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0388.data.ordinaryNum
  l070 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P005.row0382.data
  r070 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0394.data
  o071 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0395.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0395.data.ordinaryNum
  l071 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0394.data
  r071 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0406.data
  o072 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0398.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0398.data.ordinaryNum
  l072 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0394.data
  r072 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0406.data
  o073 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0400.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0400.data.ordinaryNum
  l073 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0394.data
  r073 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0406.data
  o074 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0407.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0407.data.ordinaryNum
  l074 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0407.data
  r074 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0407.data
  o075 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0408.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0408.data.ordinaryNum
  l075 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0407.data
  r075 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0420.data
  o076 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0414.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0414.data.ordinaryNum
  l076 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0407.data
  r076 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0420.data
  o077 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0421.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0421.data.ordinaryNum
  l077 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0420.data
  r077 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0431.data
  o078 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0426.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0426.data.ordinaryNum
  l078 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0420.data
  r078 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0431.data
  o079 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0432.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0432.data.ordinaryNum
  l079 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0432.data
  r079 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0432.data

theorem page007 (h : Inputs007) : OnePlusTwoGRH.BGap.Interval 1843425820758990 3118406309920000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 1843425820758990 2003960947334447 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0388 OnePlusTwoGRH.Release.Catalog.P005.row0382 OnePlusTwoGRH.Release.Catalog.P006.row0394
      1843425820758990 2003960947334446 1930102950540297 123104 126076 Joined.cell070.2 h.o070 h.l070 h.r070
  have a1 : OnePlusTwoGRH.BGap.Interval 2003960947334447 2076972715412251 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0395 OnePlusTwoGRH.Release.Catalog.P006.row0394 OnePlusTwoGRH.Release.Catalog.P006.row0406
      2003960947334447 2076972715412250 2076972715412250 126578 127589 Joined.cell071.2 h.o071 h.l071 h.r071
  have a2 : OnePlusTwoGRH.BGap.Interval 2076972715412251 2127119144653164 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0398 OnePlusTwoGRH.Release.Catalog.P006.row0394 OnePlusTwoGRH.Release.Catalog.P006.row0406
      2076972715412251 2127119144653163 2127119144653163 128097 128607 Joined.cell072.2 h.o072 h.l072 h.r072
  have a3 : OnePlusTwoGRH.BGap.Interval 2127119144653164 2299574000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0400 OnePlusTwoGRH.Release.Catalog.P006.row0394 OnePlusTwoGRH.Release.Catalog.P006.row0406
      2127119144653164 2299573999999999 2209107797056791 129120 131993 Joined.cell073.2 h.o073 h.l073 h.r073
  have a4 : OnePlusTwoGRH.BGap.Interval 2299574000000000 2327168888000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0407 OnePlusTwoGRH.Release.Catalog.P006.row0407 OnePlusTwoGRH.Release.Catalog.P006.row0407
      2299574000000000 2327168887999999 0 132519 132519 Joined.cell074.2 h.o074 h.l074 h.r074
  have a5 : OnePlusTwoGRH.BGap.Interval 2327168888000000 2499832887014852 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0408 OnePlusTwoGRH.Release.Catalog.P006.row0407 OnePlusTwoGRH.Release.Catalog.P006.row0420
      2327168888000000 2499832887014851 2499832887014851 133047 135718 Joined.cell075.2 h.o075 h.l075 h.r075
  have a6 : OnePlusTwoGRH.BGap.Interval 2499832887014852 2717531361461299 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0414 OnePlusTwoGRH.Release.Catalog.P006.row0407 OnePlusTwoGRH.Release.Catalog.P006.row0420
      2499832887014852 2717531361461298 2598289039649160 136259 139549 Joined.cell076.2 h.o076 h.l076 h.r076
  have a7 : OnePlusTwoGRH.BGap.Interval 2717531361461299 2884543729681265 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0421 OnePlusTwoGRH.Release.Catalog.P006.row0420 OnePlusTwoGRH.Release.Catalog.P006.row0431
      2717531361461299 2884543729681264 2884543729681264 140105 142351 Joined.cell077.2 h.o077 h.l077 h.r077
  have a8 : OnePlusTwoGRH.BGap.Interval 2884543729681265 3081429160000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0426 OnePlusTwoGRH.Release.Catalog.P006.row0420 OnePlusTwoGRH.Release.Catalog.P006.row0431
      2884543729681265 3081429159999999 2990534151030766 142918 145519 Joined.cell078.2 h.o078 h.l078 h.r078
  have a9 : OnePlusTwoGRH.BGap.Interval 3081429160000000 3118406309920000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0432 OnePlusTwoGRH.Release.Catalog.P006.row0432 OnePlusTwoGRH.Release.Catalog.P006.row0432
      3081429160000000 3118406309919999 0 146098 146098 Joined.cell079.2 h.o079 h.l079 h.r079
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
