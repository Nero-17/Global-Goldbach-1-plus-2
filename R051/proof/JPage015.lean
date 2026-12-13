import JInterval
import JQuick015

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs015 : Prop where
  o150 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0815.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0815.data.ordinaryNum
  l150 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0814.data
  r150 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0814.data
  o151 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P014.row0815.ordinary OnePlusTwoGRH.Release.Catalog.P014.row0815.data.ordinaryNum
  l151 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P014.row0814.data
  r151 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0820.data
  o152 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0821.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0821.data.ordinaryNum
  l152 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0820.data
  r152 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0828.data
  o153 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0827.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0827.data.ordinaryNum
  l153 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0820.data
  r153 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0828.data
  o154 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0831.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0831.data.ordinaryNum
  l154 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0829.data
  r154 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0829.data
  o155 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0831.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0831.data.ordinaryNum
  l155 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0829.data
  r155 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0843.data
  o156 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0834.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0834.data.ordinaryNum
  l156 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0829.data
  r156 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0843.data
  o157 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0837.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0837.data.ordinaryNum
  l157 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0829.data
  r157 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0843.data
  o158 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0846.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0846.data.ordinaryNum
  l158 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0843.data
  r158 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0857.data
  o159 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0849.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0849.data.ordinaryNum
  l159 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0843.data
  r159 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0857.data

theorem page015 (h : Inputs015) : OnePlusTwoGRH.BGap.Interval 750000000000000000 1315931779235840000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 750000000000000000 765000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0815 OnePlusTwoGRH.Release.Catalog.P014.row0814 OnePlusTwoGRH.Release.Catalog.P014.row0814
      750000000000000000 764999999999999999 0 920517 914578 Joined.cell150.2 h.o150 h.l150 h.r150
  have a1 : OnePlusTwoGRH.BGap.Interval 765000000000000000 860520960000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P014.row0815 OnePlusTwoGRH.Release.Catalog.P014.row0814 OnePlusTwoGRH.Release.Catalog.P015.row0820
      765000000000000000 860520959999999999 841985881928450028 920517 951161 Joined.cell151.2 h.o151 h.l151 h.r151
  have a2 : OnePlusTwoGRH.BGap.Interval 860520960000000000 948989263872000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0821 OnePlusTwoGRH.Release.Catalog.P015.row0820 OnePlusTwoGRH.Release.Catalog.P015.row0828
      860520960000000000 948989263871999999 948989263871999999 957338 982699 Joined.cell152.2 h.o152 h.l152 h.r152
  have a3 : OnePlusTwoGRH.BGap.Interval 948989263872000000 1000000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0827 OnePlusTwoGRH.Release.Catalog.P015.row0820 OnePlusTwoGRH.Release.Catalog.P015.row0828
      948989263872000000 999999999999999999 959178565865609111 995631 1000000 Joined.cell153.2 h.o153 h.l153 h.r153
  have a4 : OnePlusTwoGRH.BGap.Interval 1000000000000000000 1016000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0831 OnePlusTwoGRH.Release.Catalog.P015.row0829 OnePlusTwoGRH.Release.Catalog.P015.row0829
      1000000000000000000 1015999999999999999 0 1013160 1005306 Joined.cell154.2 h.o154 h.l154 h.r154
  have a5 : OnePlusTwoGRH.BGap.Interval 1016000000000000000 1056640000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0831 OnePlusTwoGRH.Release.Catalog.P015.row0829 OnePlusTwoGRH.Release.Catalog.P015.row0843
      1016000000000000000 1056639999999999999 1056639999999999999 1013160 1018535 Joined.cell155.2 h.o155 h.l155 h.r155
  have a6 : OnePlusTwoGRH.BGap.Interval 1056640000000000000 1081600000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0834 OnePlusTwoGRH.Release.Catalog.P015.row0829 OnePlusTwoGRH.Release.Catalog.P015.row0843
      1056640000000000000 1081599999999999999 1081599999999999999 1026492 1026492 Joined.cell156.2 h.o156 h.l156 h.r156
  have a7 : OnePlusTwoGRH.BGap.Interval 1081600000000000000 1216652902400000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0837 OnePlusTwoGRH.Release.Catalog.P015.row0829 OnePlusTwoGRH.Release.Catalog.P015.row0843
      1081600000000000000 1216652902399999999 1145141169472918229 1040000 1067552 Joined.cell157.2 h.o157 h.l157 h.r157
  have a8 : OnePlusTwoGRH.BGap.Interval 1216652902400000000 1285564122791936000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0846 OnePlusTwoGRH.Release.Catalog.P015.row0843 OnePlusTwoGRH.Release.Catalog.P015.row0857
      1216652902400000000 1285564122791935999 1285564122791935999 1081600 1087339 Joined.cell158.2 h.o158 h.l158 h.r158
  have a9 : OnePlusTwoGRH.BGap.Interval 1285564122791936000 1315931779235840000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0849 OnePlusTwoGRH.Release.Catalog.P015.row0843 OnePlusTwoGRH.Release.Catalog.P015.row0857
      1285564122791936000 1315931779235839999 1315931779235839999 1095834 1095834 Joined.cell159.2 h.o159 h.l159 h.r159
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
