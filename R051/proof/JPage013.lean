import JInterval
import JQuick013

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs013 : Prop where
  o130 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P013.row0730.ordinary OnePlusTwoGRH.Release.Catalog.P013.row0730.data.ordinaryNum
  l130 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0729.data
  r130 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0729.data
  o131 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P013.row0730.ordinary OnePlusTwoGRH.Release.Catalog.P013.row0730.data.ordinaryNum
  l131 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0729.data
  r131 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0735.data
  o132 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P013.row0736.ordinary OnePlusTwoGRH.Release.Catalog.P013.row0736.data.ordinaryNum
  l132 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0735.data
  r132 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0744.data
  o133 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P013.row0746.ordinary OnePlusTwoGRH.Release.Catalog.P013.row0746.data.ordinaryNum
  l133 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0745.data
  r133 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0745.data
  o134 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P013.row0746.ordinary OnePlusTwoGRH.Release.Catalog.P013.row0746.data.ordinaryNum
  l134 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0745.data
  r134 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0757.data
  o135 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P013.row0750.ordinary OnePlusTwoGRH.Release.Catalog.P013.row0750.data.ordinaryNum
  l135 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0745.data
  r135 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0757.data
  o136 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P013.row0758.ordinary OnePlusTwoGRH.Release.Catalog.P013.row0758.data.ordinaryNum
  l136 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0757.data
  r136 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0770.data
  o137 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P013.row0762.ordinary OnePlusTwoGRH.Release.Catalog.P013.row0762.data.ordinaryNum
  l137 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0757.data
  r137 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0770.data
  o138 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P013.row0764.ordinary OnePlusTwoGRH.Release.Catalog.P013.row0764.data.ordinaryNum
  l138 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P013.row0757.data
  r138 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0770.data
  o139 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0772.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0772.data.ordinaryNum
  l139 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0771.data
  r139 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0771.data

theorem page013 (h : Inputs013) : OnePlusTwoGRH.BGap.Interval 140000000000000000 336600000000000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 140000000000000000 143360000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P013.row0730 OnePlusTwoGRH.Release.Catalog.P013.row0729 OnePlusTwoGRH.Release.Catalog.P013.row0729
      140000000000000000 143359999999999999 0 527428 523371 Joined.cell130.2 h.o130 h.l130 h.r130
  have a1 : OnePlusTwoGRH.BGap.Interval 143360000000000000 165010598789120000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P013.row0730 OnePlusTwoGRH.Release.Catalog.P013.row0729 OnePlusTwoGRH.Release.Catalog.P013.row0735
      143360000000000000 165010598789119999 159066570739609439 527428 548493 Joined.cell131.2 h.o131 h.l131 h.r131
  have a2 : OnePlusTwoGRH.BGap.Interval 165010598789120000 200100000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P013.row0736 OnePlusTwoGRH.Release.Catalog.P013.row0735 OnePlusTwoGRH.Release.Catalog.P013.row0744
      165010598789120000 200099999999999999 187217789152620974 552745 584901 Joined.cell132.2 h.o132 h.l132 h.r132
  have a3 : OnePlusTwoGRH.BGap.Interval 200000000000000000 204000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P013.row0746 OnePlusTwoGRH.Release.Catalog.P013.row0745 OnePlusTwoGRH.Release.Catalog.P013.row0745
      200000000000000000 203999999999999999 0 592500 588677 Joined.cell133.2 h.o133 h.l133 h.r133
  have a4 : OnePlusTwoGRH.BGap.Interval 204000000000000000 216320000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P013.row0746 OnePlusTwoGRH.Release.Catalog.P013.row0745 OnePlusTwoGRH.Release.Catalog.P013.row0757
      204000000000000000 216319999999999999 216319999999999999 592500 600297 Joined.cell134.2 h.o134 h.l134 h.r134
  have a5 : OnePlusTwoGRH.BGap.Interval 216320000000000000 258125079773184000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P013.row0750 OnePlusTwoGRH.Release.Catalog.P013.row0745 OnePlusTwoGRH.Release.Catalog.P013.row0757
      216320000000000000 258125079773183999 236153412065595095 608196 636713 Joined.cell135.2 h.o135 h.l135 h.r135
  have a6 : OnePlusTwoGRH.BGap.Interval 258125079773184000 273713810081054720 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P013.row0758 OnePlusTwoGRH.Release.Catalog.P013.row0757 OnePlusTwoGRH.Release.Catalog.P014.row0770
      258125079773184000 273713810081054719 273713810081054719 640848 649281 Joined.cell136.2 h.o136 h.l136 h.r136
  have a7 : OnePlusTwoGRH.BGap.Interval 273713810081054720 284662362484296908 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P013.row0762 OnePlusTwoGRH.Release.Catalog.P013.row0757 OnePlusTwoGRH.Release.Catalog.P014.row0770
      273713810081054720 284662362484296907 284662362484296907 657825 657825 Joined.cell137.2 h.o137 h.l137 h.r137
  have a8 : OnePlusTwoGRH.BGap.Interval 284662362484296908 330000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P013.row0764 OnePlusTwoGRH.Release.Catalog.P013.row0757 OnePlusTwoGRH.Release.Catalog.P014.row0770
      284662362484296908 329999999999999999 298690961460350386 666482 691043 Joined.cell138.2 h.o138 h.l138 h.r138
  have a9 : OnePlusTwoGRH.BGap.Interval 330000000000000000 336600000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0772 OnePlusTwoGRH.Release.Catalog.P014.row0771 OnePlusTwoGRH.Release.Catalog.P014.row0771
      330000000000000000 336599999999999999 0 700137 695619 Joined.cell139.2 h.o139 h.l139 h.r139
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
