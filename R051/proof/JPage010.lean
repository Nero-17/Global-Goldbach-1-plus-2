import JInterval
import JQuick010

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs010 : Prop where
  o100 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P009.row0569.ordinary OnePlusTwoGRH.Release.Catalog.P009.row0569.data.ordinaryNum
  l100 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P009.row0569.data
  r100 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0582.data
  o101 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P010.row0583.ordinary OnePlusTwoGRH.Release.Catalog.P010.row0583.data.ordinaryNum
  l101 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0582.data
  r101 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0607.data
  o102 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P010.row0591.ordinary OnePlusTwoGRH.Release.Catalog.P010.row0591.data.ordinaryNum
  l102 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0582.data
  r102 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0607.data
  o103 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P010.row0596.ordinary OnePlusTwoGRH.Release.Catalog.P010.row0596.data.ordinaryNum
  l103 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0582.data
  r103 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0607.data
  o104 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P010.row0608.ordinary OnePlusTwoGRH.Release.Catalog.P010.row0608.data.ordinaryNum
  l104 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0608.data
  r104 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0608.data
  o105 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P010.row0608.ordinary OnePlusTwoGRH.Release.Catalog.P010.row0608.data.ordinaryNum
  l105 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0608.data
  r105 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0614.data
  o106 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P010.row0616.ordinary OnePlusTwoGRH.Release.Catalog.P010.row0616.data.ordinaryNum
  l106 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0615.data
  r106 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0615.data
  o107 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P010.row0616.ordinary OnePlusTwoGRH.Release.Catalog.P010.row0616.data.ordinaryNum
  l107 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0615.data
  r107 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0627.data
  o108 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P010.row0620.ordinary OnePlusTwoGRH.Release.Catalog.P010.row0620.data.ordinaryNum
  l108 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P010.row0615.data
  r108 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0627.data
  o109 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P011.row0628.ordinary OnePlusTwoGRH.Release.Catalog.P011.row0628.data.ordinaryNum
  l109 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0627.data
  r109 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P011.row0637.data

theorem page010 (h : Inputs010) : OnePlusTwoGRH.BGap.Interval 7666202880000000 17000000000000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 7666202880000000 8286174170825005 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P009.row0569 OnePlusTwoGRH.Release.Catalog.P009.row0569 OnePlusTwoGRH.Release.Catalog.P010.row0582
      7666202880000000 8286174170825004 8286174170825004 197179 202357 Joined.cell100.2 h.o100 h.l100 h.r100
  have a1 : OnePlusTwoGRH.BGap.Interval 8286174170825005 8692363979492392 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P010.row0583 OnePlusTwoGRH.Release.Catalog.P010.row0582 OnePlusTwoGRH.Release.Catalog.P010.row0607
      8286174170825005 8692363979492391 8692363979492391 202761 205611 Joined.cell101.2 h.o101 h.l101 h.r101
  have a2 : OnePlusTwoGRH.BGap.Interval 8692363979492392 8956282981810085 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P010.row0591 OnePlusTwoGRH.Release.Catalog.P010.row0582 OnePlusTwoGRH.Release.Catalog.P010.row0607
      8692363979492392 8956282981810084 8956282981810084 206022 207672 Joined.cell102.2 h.o102 h.l102 h.r102
  have a3 : OnePlusTwoGRH.BGap.Interval 8956282981810085 9601804800000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P010.row0596 OnePlusTwoGRH.Release.Catalog.P010.row0582 OnePlusTwoGRH.Release.Catalog.P010.row0607
      8956282981810085 9601804799999999 9199758671868250 208086 212546 Joined.cell103.2 h.o103 h.l103 h.r103
  have a4 : OnePlusTwoGRH.BGap.Interval 9601804800000000 9659415628800000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P010.row0608 OnePlusTwoGRH.Release.Catalog.P010.row0608 OnePlusTwoGRH.Release.Catalog.P010.row0608
      9601804800000000 9659415628799999 0 212970 212970 Joined.cell104.2 h.o104 h.l104 h.r104
  have a5 : OnePlusTwoGRH.BGap.Interval 9659415628800000 10000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P010.row0608 OnePlusTwoGRH.Release.Catalog.P010.row0608 OnePlusTwoGRH.Release.Catalog.P010.row0614
      9659415628800000 9999999999999999 9999999999999999 212970 215444 Joined.cell105.2 h.o105 h.l105 h.r105
  have a6 : OnePlusTwoGRH.BGap.Interval 10000000000000000 10240000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P010.row0616 OnePlusTwoGRH.Release.Catalog.P010.row0615 OnePlusTwoGRH.Release.Catalog.P010.row0615
      10000000000000000 10239999999999999 0 218837 217154 Joined.cell106.2 h.o106 h.l106 h.r106
  have a7 : OnePlusTwoGRH.BGap.Interval 10240000000000000 11246632960000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P010.row0616 OnePlusTwoGRH.Release.Catalog.P010.row0615 OnePlusTwoGRH.Release.Catalog.P011.row0627
      10240000000000000 11246632959999999 11246632959999999 218837 224048 Joined.cell107.2 h.o107 h.l107 h.r107
  have a8 : OnePlusTwoGRH.BGap.Interval 11246632960000000 13566494794694639 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P010.row0620 OnePlusTwoGRH.Release.Catalog.P010.row0615 OnePlusTwoGRH.Release.Catalog.P011.row0627
      11246632960000000 13566494794694638 12077956455776116 225785 238501 Joined.cell108.2 h.o108 h.l108 h.r108
  have a9 : OnePlusTwoGRH.BGap.Interval 13566494794694639 17000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P011.row0628 OnePlusTwoGRH.Release.Catalog.P011.row0627 OnePlusTwoGRH.Release.Catalog.P011.row0637
      13566494794694639 16999999999999999 15632229433767754 240350 257129 Joined.cell109.2 h.o109 h.l109 h.r109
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
