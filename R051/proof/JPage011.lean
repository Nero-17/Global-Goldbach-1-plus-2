import JInterval
import JQuick011

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs011 : Prop where
  o110 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0639.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0639.data.ordinaryNum
  l110 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0638.data
  r110 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0638.data
  o111 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0639.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0639.data.ordinaryNum
  l111 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0638.data
  r111 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0642.data
  o112 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0643.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0643.data.ordinaryNum
  l112 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0642.data
  r112 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0653.data
  o113 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0647.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0647.data.ordinaryNum
  l113 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0642.data
  r113 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0653.data
  o114 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0655.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0655.data.ordinaryNum
  l114 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0653.data
  r114 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0664.data
  o115 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0659.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0659.data.ordinaryNum
  l115 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0653.data
  r115 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0664.data
  o116 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0666.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0666.data.ordinaryNum
  l116 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0665.data
  r116 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0665.data
  o117 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0666.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0666.data.ordinaryNum
  l117 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0665.data
  r117 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0675.data
  o118 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0672.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0672.data.ordinaryNum
  l118 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0665.data
  r118 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0675.data
  o119 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0672.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0672.data.ordinaryNum
  l119 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0675.data
  r119 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0682.data

theorem page011 (h : Inputs011) : OnePlusTwoGRH.BGap.Interval 17000000000000000 48797943759199788 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 17000000000000000 17408000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0639 OnePlusTwoGRH.Release.Catalog.P011.row0638 OnePlusTwoGRH.Release.Catalog.P011.row0638
      17000000000000000 17407999999999999 0 261179 259169 Joined.cell110.2 h.o110 h.l110 h.r110
  have a1 : OnePlusTwoGRH.BGap.Interval 17408000000000000 19119276032000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0639 OnePlusTwoGRH.Release.Catalog.P011.row0638 OnePlusTwoGRH.Release.Catalog.P011.row0642
      17408000000000000 19119276031999999 18908339219835203 261179 267398 Joined.cell111.2 h.o111 h.l111 h.r111
  have a2 : OnePlusTwoGRH.BGap.Interval 19119276032000000 20998777343049728 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0643 OnePlusTwoGRH.Release.Catalog.P011.row0642 OnePlusTwoGRH.Release.Catalog.P011.row0653
      19119276032000000 20998777343049727 20998777343049727 269471 275888 Joined.cell112.2 h.o112 h.l112 h.r112
  have a3 : OnePlusTwoGRH.BGap.Interval 20998777343049728 24736553074498938 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0647 OnePlusTwoGRH.Release.Catalog.P011.row0642 OnePlusTwoGRH.Release.Catalog.P011.row0653
      20998777343049728 24736553074498937 22329674183561065 278026 291372 Joined.cell113.2 h.o113 h.l113 h.r113
  have a4 : OnePlusTwoGRH.BGap.Interval 24736553074498938 27168255187934481 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0655 OnePlusTwoGRH.Release.Catalog.P011.row0653 OnePlusTwoGRH.Release.Catalog.P011.row0664
      24736553074498938 27168255187934480 27168255187934480 295961 300622 Joined.cell114.2 h.o114 h.l114 h.r114
  have a5 : OnePlusTwoGRH.BGap.Interval 27168255187934481 32000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0659 OnePlusTwoGRH.Release.Catalog.P011.row0653 OnePlusTwoGRH.Release.Catalog.P011.row0664
      27168255187934481 31999999999999999 28857666157308277 305357 317481 Joined.cell115.2 h.o115 h.l115 h.r115
  have a6 : OnePlusTwoGRH.BGap.Interval 32000000000000000 32768000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0666 OnePlusTwoGRH.Release.Catalog.P011.row0665 OnePlusTwoGRH.Release.Catalog.P011.row0665
      32000000000000000 32767999999999999 0 322481 320000 Joined.cell116.2 h.o116 h.l116 h.r116
  have a7 : OnePlusTwoGRH.BGap.Interval 32768000000000000 36832722944000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0666 OnePlusTwoGRH.Release.Catalog.P011.row0665 OnePlusTwoGRH.Release.Catalog.P012.row0675
      32768000000000000 36832722943999999 36832722943999999 322481 332720 Joined.cell117.2 h.o117 h.l117 h.r117
  have a8 : OnePlusTwoGRH.BGap.Interval 36832722944000000 41424411586853863 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0672 OnePlusTwoGRH.Release.Catalog.P011.row0665 OnePlusTwoGRH.Release.Catalog.P012.row0675
      36832722944000000 41424411586853862 37884884506353137 337960 346008 Joined.cell118.2 h.o118 h.l118 h.r118
  have a9 : OnePlusTwoGRH.BGap.Interval 41424411586853863 48797943759199788 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0672 OnePlusTwoGRH.Release.Catalog.P012.row0675 OnePlusTwoGRH.Release.Catalog.P012.row0682
      41424411586853863 48797943759199787 46550131692901365 337960 365427 Joined.cell119.2 h.o119 h.l119 h.r119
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
