import JInterval
import JQuick012

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs012 : Prop where
  o120 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P012.row0684.ordinary OnePlusTwoGRH.Release.Catalog.P012.row0684.data.ordinaryNum
  l120 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0682.data
  r120 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0691.data
  o121 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P012.row0693.ordinary OnePlusTwoGRH.Release.Catalog.P012.row0693.data.ordinaryNum
  l121 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0692.data
  r121 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0692.data
  o122 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P012.row0693.ordinary OnePlusTwoGRH.Release.Catalog.P012.row0693.data.ordinaryNum
  l122 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0692.data
  r122 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0703.data
  o123 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P012.row0697.ordinary OnePlusTwoGRH.Release.Catalog.P012.row0697.data.ordinaryNum
  l123 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0692.data
  r123 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0703.data
  o124 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P012.row0705.ordinary OnePlusTwoGRH.Release.Catalog.P012.row0705.data.ordinaryNum
  l124 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0703.data
  r124 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0713.data
  o125 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P012.row0709.ordinary OnePlusTwoGRH.Release.Catalog.P012.row0709.data.ordinaryNum
  l125 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0703.data
  r125 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0713.data
  o126 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P012.row0715.ordinary OnePlusTwoGRH.Release.Catalog.P012.row0715.data.ordinaryNum
  l126 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0714.data
  r126 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0714.data
  o127 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P012.row0715.ordinary OnePlusTwoGRH.Release.Catalog.P012.row0715.data.ordinaryNum
  l127 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0714.data
  r127 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0718.data
  o128 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P012.row0719.ordinary OnePlusTwoGRH.Release.Catalog.P012.row0719.data.ordinaryNum
  l128 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0718.data
  r128 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0728.data
  o129 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P013.row0723.ordinary OnePlusTwoGRH.Release.Catalog.P013.row0723.data.ordinaryNum
  l129 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P012.row0718.data
  r129 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0728.data

theorem page012 (h : Inputs012) : OnePlusTwoGRH.BGap.Interval 48797943759199788 140000000000000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 48797943759199788 60000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P012.row0684 OnePlusTwoGRH.Release.Catalog.P012.row0682 OnePlusTwoGRH.Release.Catalog.P012.row0691
      48797943759199788 59999999999999999 55756234789464292 371183 391487 Joined.cell120.2 h.o120 h.l120 h.r120
  have a1 : OnePlusTwoGRH.BGap.Interval 60000000000000000 61440000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P012.row0693 OnePlusTwoGRH.Release.Catalog.P012.row0692 OnePlusTwoGRH.Release.Catalog.P012.row0692
      60000000000000000 61439999999999999 0 397653 394594 Joined.cell121.2 h.o121 h.l121 h.r121
  have a2 : OnePlusTwoGRH.BGap.Interval 61440000000000000 65898240000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P012.row0693 OnePlusTwoGRH.Release.Catalog.P012.row0692 OnePlusTwoGRH.Release.Catalog.P012.row0703
      61440000000000000 65898239999999999 65898239999999999 397653 403917 Joined.cell122.2 h.o122 h.l122 h.r122
  have a3 : OnePlusTwoGRH.BGap.Interval 65898240000000000 79491180437663907 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P012.row0697 OnePlusTwoGRH.Release.Catalog.P012.row0692 OnePlusTwoGRH.Release.Catalog.P012.row0703
      65898240000000000 79491180437663906 71613729884940633 410279 429972 Joined.cell123.2 h.o123 h.l123 h.r123
  have a4 : OnePlusTwoGRH.BGap.Interval 79491180437663907 87305481439408019 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P012.row0705 OnePlusTwoGRH.Release.Catalog.P012.row0703 OnePlusTwoGRH.Release.Catalog.P012.row0713
      79491180437663907 87305481439408018 87305481439408018 436744 443623 Joined.cell124.2 h.o124 h.l124 h.r124
  have a5 : OnePlusTwoGRH.BGap.Interval 87305481439408019 100000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P012.row0709 OnePlusTwoGRH.Release.Catalog.P012.row0703 OnePlusTwoGRH.Release.Catalog.P012.row0713
      87305481439408019 99999999999999999 91598764857190518 450611 464159 Joined.cell125.2 h.o125 h.l125 h.r125
  have a6 : OnePlusTwoGRH.BGap.Interval 100000000000000000 102400000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P012.row0715 OnePlusTwoGRH.Release.Catalog.P012.row0714 OnePlusTwoGRH.Release.Catalog.P012.row0714
      100000000000000000 102399999999999999 0 471470 467843 Joined.cell126.2 h.o126 h.l126 h.r126
  have a7 : OnePlusTwoGRH.BGap.Interval 102400000000000000 112466329600000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P012.row0715 OnePlusTwoGRH.Release.Catalog.P012.row0714 OnePlusTwoGRH.Release.Catalog.P012.row0718
      102400000000000000 112466329599999999 111638881646116863 471470 482697 Joined.cell127.2 h.o127 h.l127 h.r127
  have a8 : OnePlusTwoGRH.BGap.Interval 112466329600000000 123522219664998400 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P012.row0719 OnePlusTwoGRH.Release.Catalog.P012.row0718 OnePlusTwoGRH.Release.Catalog.P013.row0728
      112466329600000000 123522219664998399 123522219664998399 486439 498022 Joined.cell128.2 h.o128 h.l128 h.r128
  have a9 : OnePlusTwoGRH.BGap.Interval 123522219664998400 140000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P013.row0723 OnePlusTwoGRH.Release.Catalog.P012.row0718 OnePlusTwoGRH.Release.Catalog.P013.row0728
      123522219664998400 139999999999999999 129090299714898925 501883 519250 Joined.cell129.2 h.o129 h.l129 h.r129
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
