import JInterval
import JQuick008

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs008 : Prop where
  o080 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P006.row0432.ordinary OnePlusTwoGRH.Release.Catalog.P006.row0432.data.ordinaryNum
  l080 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P006.row0432.data
  r080 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0443.data
  o081 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P007.row0444.ordinary OnePlusTwoGRH.Release.Catalog.P007.row0444.data.ordinaryNum
  l081 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0443.data
  r081 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0453.data
  o082 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P007.row0454.ordinary OnePlusTwoGRH.Release.Catalog.P007.row0454.data.ordinaryNum
  l082 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0454.data
  r082 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0454.data
  o083 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P007.row0455.ordinary OnePlusTwoGRH.Release.Catalog.P007.row0455.data.ordinaryNum
  l083 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0454.data
  r083 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0475.data
  o084 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P007.row0461.ordinary OnePlusTwoGRH.Release.Catalog.P007.row0461.data.ordinaryNum
  l084 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0454.data
  r084 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0475.data
  o085 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P007.row0464.ordinary OnePlusTwoGRH.Release.Catalog.P007.row0464.data.ordinaryNum
  l085 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0454.data
  r085 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0475.data
  o086 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P007.row0466.ordinary OnePlusTwoGRH.Release.Catalog.P007.row0466.data.ordinaryNum
  l086 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0454.data
  r086 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0475.data
  o087 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P007.row0469.ordinary OnePlusTwoGRH.Release.Catalog.P007.row0469.data.ordinaryNum
  l087 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0454.data
  r087 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0475.data
  o088 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P007.row0476.ordinary OnePlusTwoGRH.Release.Catalog.P007.row0476.data.ordinaryNum
  l088 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0475.data
  r088 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0490.data
  o089 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P007.row0480.ordinary OnePlusTwoGRH.Release.Catalog.P007.row0480.data.ordinaryNum
  l089 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P007.row0475.data
  r089 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P008.row0490.data

theorem page008 (h : Inputs008) : OnePlusTwoGRH.BGap.Interval 3118406309920000 4622487892120766 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 3118406309920000 3555644542523458 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P006.row0432 OnePlusTwoGRH.Release.Catalog.P006.row0432 OnePlusTwoGRH.Release.Catalog.P007.row0443
      3118406309920000 3555644542523457 3449350580837582 146098 152630 Joined.cell080.2 h.o080 h.l080 h.r080
  have a1 : OnePlusTwoGRH.BGap.Interval 3555644542523458 4000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P007.row0444 OnePlusTwoGRH.Release.Catalog.P007.row0443 OnePlusTwoGRH.Release.Catalog.P007.row0453
      3555644542523458 3999999999999999 3907112399379764 153238 158741 Joined.cell081.2 h.o081 h.l081 h.r081
  have a2 : OnePlusTwoGRH.BGap.Interval 4000000000000000 4020000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P007.row0454 OnePlusTwoGRH.Release.Catalog.P007.row0454 OnePlusTwoGRH.Release.Catalog.P007.row0454
      4000000000000000 4019999999999999 0 159005 159005 Joined.cell082.2 h.o082 h.l082 h.r082
  have a3 : OnePlusTwoGRH.BGap.Interval 4020000000000000 4142117587762937 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P007.row0455 OnePlusTwoGRH.Release.Catalog.P007.row0454 OnePlusTwoGRH.Release.Catalog.P007.row0475
      4020000000000000 4142117587762936 4142117587762936 159269 160599 Joined.cell083.2 h.o083 h.l083 h.r083
  have a4 : OnePlusTwoGRH.BGap.Interval 4142117587762937 4204560528163160 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P007.row0461 OnePlusTwoGRH.Release.Catalog.P007.row0454 OnePlusTwoGRH.Release.Catalog.P007.row0475
      4142117587762937 4204560528163159 4204560528163159 160866 161402 Joined.cell084.2 h.o084 h.l084 h.r084
  have a5 : OnePlusTwoGRH.BGap.Interval 4204560528163160 4246711247457994 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P007.row0464 OnePlusTwoGRH.Release.Catalog.P007.row0454 OnePlusTwoGRH.Release.Catalog.P007.row0475
      4204560528163160 4246711247457993 4246711247457993 161670 161939 Joined.cell085.2 h.o085 h.l085 h.r085
  have a6 : OnePlusTwoGRH.BGap.Interval 4246711247457994 4310730950352327 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P007.row0466 OnePlusTwoGRH.Release.Catalog.P007.row0454 OnePlusTwoGRH.Release.Catalog.P007.row0475
      4246711247457994 4310730950352326 4310730950352326 162209 162749 Joined.cell086.2 h.o086 h.l086 h.r086
  have a7 : OnePlusTwoGRH.BGap.Interval 4310730950352327 4463888621392102 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P007.row0469 OnePlusTwoGRH.Release.Catalog.P007.row0454 OnePlusTwoGRH.Release.Catalog.P007.row0475
      4310730950352327 4463888621392101 4393712264854136 163020 164654 Joined.cell087.2 h.o087 h.l087 h.r087
  have a8 : OnePlusTwoGRH.BGap.Interval 4463888621392102 4553838211847392 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P007.row0476 OnePlusTwoGRH.Release.Catalog.P007.row0475 OnePlusTwoGRH.Release.Catalog.P008.row0490
      4463888621392102 4553838211847391 4553838211847391 164928 165753 Joined.cell088.2 h.o088 h.l088 h.r088
  have a9 : OnePlusTwoGRH.BGap.Interval 4553838211847392 4622487892120766 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P007.row0480 OnePlusTwoGRH.Release.Catalog.P007.row0475 OnePlusTwoGRH.Release.Catalog.P008.row0490
      4553838211847392 4622487892120765 4622487892120765 166028 166581 Joined.cell089.2 h.o089 h.l089 h.r089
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
