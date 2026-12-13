import JInterval
import JQuick014

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs014 : Prop where
  o140 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0772.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0772.data.ordinaryNum
  l140 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0771.data
  r140 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0781.data
  o141 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0776.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0776.data.ordinaryNum
  l141 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0771.data
  r141 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0781.data
  o142 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0782.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0782.data.ordinaryNum
  l142 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0781.data
  r142 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0792.data
  o143 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0786.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0786.data.ordinaryNum
  l143 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0781.data
  r143 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0792.data
  o144 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0794.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0794.data.ordinaryNum
  l144 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0793.data
  r144 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0793.data
  o145 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0794.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0794.data.ordinaryNum
  l145 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0793.data
  r145 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0802.data
  o146 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0798.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0798.data.ordinaryNum
  l146 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0793.data
  r146 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0802.data
  o147 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0804.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0804.data.ordinaryNum
  l147 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0802.data
  r147 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0813.data
  o148 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0806.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0806.data.ordinaryNum
  l148 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0802.data
  r148 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0813.data
  o149 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0808.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0808.data.ordinaryNum
  l149 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0802.data
  r149 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0813.data

theorem page014 (h : Inputs014) : OnePlusTwoGRH.BGap.Interval 336600000000000000 750000000000000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 336600000000000000 364066560000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0772 OnePlusTwoGRH.Release.Catalog.P014.row0771 OnePlusTwoGRH.Release.Catalog.P014.row0781
      336600000000000000 364066559999999999 364066559999999999 700137 714048 Joined.cell140.2 h.o140 h.l140 h.r140
  have a1 : OnePlusTwoGRH.BGap.Interval 364066560000000000 409525366947840000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0776 OnePlusTwoGRH.Release.Catalog.P014.row0771 OnePlusTwoGRH.Release.Catalog.P014.row0781
      364066560000000000 409525366947839999 383355810683924160 718685 742610 Joined.cell141.2 h.o141 h.l141 h.r141
  have a2 : OnePlusTwoGRH.BGap.Interval 409525366947840000 442942636890783744 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0782 OnePlusTwoGRH.Release.Catalog.P014.row0781 OnePlusTwoGRH.Release.Catalog.P014.row0792
      409525366947840000 442942636890783743 442942636890783743 747432 762283 Joined.cell142.2 h.o142 h.l142 h.r142
  have a3 : OnePlusTwoGRH.BGap.Interval 442942636890783744 500000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0786 OnePlusTwoGRH.Release.Catalog.P014.row0781 OnePlusTwoGRH.Release.Catalog.P014.row0792
      442942636890783744 499999999999999999 465759720523170696 767233 793701 Joined.cell143.2 h.o143 h.l143 h.r143
  have a4 : OnePlusTwoGRH.BGap.Interval 500000000000000000 510000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0794 OnePlusTwoGRH.Release.Catalog.P014.row0793 OnePlusTwoGRH.Release.Catalog.P014.row0793
      500000000000000000 509999999999999999 0 804146 798957 Joined.cell144.2 h.o144 h.l144 h.r144
  have a5 : OnePlusTwoGRH.BGap.Interval 510000000000000000 551616000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0794 OnePlusTwoGRH.Release.Catalog.P014.row0793 OnePlusTwoGRH.Release.Catalog.P014.row0802
      510000000000000000 551615999999999999 551615999999999999 804146 820123 Joined.cell145.2 h.o145 h.l145 h.r145
  have a6 : OnePlusTwoGRH.BGap.Interval 551616000000000000 608326451200000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0798 OnePlusTwoGRH.Release.Catalog.P014.row0793 OnePlusTwoGRH.Release.Catalog.P014.row0802
      551616000000000000 608326451199999999 574512674086042311 825449 847317 Joined.cell146.2 h.o146 h.l146 h.r146
  have a7 : OnePlusTwoGRH.BGap.Interval 608326451200000000 645312699432960000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0804 OnePlusTwoGRH.Release.Catalog.P014.row0802 OnePlusTwoGRH.Release.Catalog.P014.row0813
      608326451200000000 645312699432959999 645312699432959999 858467 864152 Joined.cell147.2 h.o147 h.l147 h.r147
  have a8 : OnePlusTwoGRH.BGap.Interval 645312699432960000 671125207410278400 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0806 OnePlusTwoGRH.Release.Catalog.P014.row0802 OnePlusTwoGRH.Release.Catalog.P014.row0813
      645312699432960000 671125207410278399 671125207410278399 869764 875524 Joined.cell148.2 h.o148 h.l148 h.r148
  have a9 : OnePlusTwoGRH.BGap.Interval 671125207410278400 750000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0808 OnePlusTwoGRH.Release.Catalog.P014.row0802 OnePlusTwoGRH.Release.Catalog.P014.row0813
      671125207410278400 749999999999999999 694724895240858201 881209 908561 Joined.cell149.2 h.o149 h.l149 h.r149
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
