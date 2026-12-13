import JInterval
import JQuick018

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs018 : Prop where
  o180 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P017.row0951.ordinary OnePlusTwoGRH.Release.Catalog.P017.row0951.data.ordinaryNum
  l180 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0940.data
  r180 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  o181 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P017.row0954.ordinary OnePlusTwoGRH.Release.Catalog.P017.row0954.data.ordinaryNum
  l181 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0940.data
  r181 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  o182 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P017.row0957.ordinary OnePlusTwoGRH.Release.Catalog.P017.row0957.data.ordinaryNum
  l182 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0940.data
  r182 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  o183 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P017.row0960.ordinary OnePlusTwoGRH.Release.Catalog.P017.row0960.data.ordinaryNum
  l183 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0940.data
  r183 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  o184 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P018.row0963.ordinary OnePlusTwoGRH.Release.Catalog.P018.row0963.data.ordinaryNum
  l184 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0940.data
  r184 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  o185 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P018.row0975.ordinary OnePlusTwoGRH.Release.Catalog.P018.row0975.data.ordinaryNum
  l185 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  r185 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row1004.data
  o186 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P018.row0984.ordinary OnePlusTwoGRH.Release.Catalog.P018.row0984.data.ordinaryNum
  l186 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  r186 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row1004.data
  o187 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P018.row0987.ordinary OnePlusTwoGRH.Release.Catalog.P018.row0987.data.ordinaryNum
  l187 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  r187 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row1004.data
  o188 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P018.row0990.ordinary OnePlusTwoGRH.Release.Catalog.P018.row0990.data.ordinaryNum
  l188 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  r188 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row1004.data
  o189 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P018.row0996.ordinary OnePlusTwoGRH.Release.Catalog.P018.row0996.data.ordinaryNum
  l189 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  r189 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row1004.data

theorem page018 (h : Inputs018) : OnePlusTwoGRH.BGap.Interval 3238699520367308800 4002000000000000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 3238699520367308800 3264505891047526400 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P017.row0951 OnePlusTwoGRH.Release.Catalog.P017.row0940 OnePlusTwoGRH.Release.Catalog.P018.row0974
      3238699520367308800 3264505891047526399 3264505891047526399 1481476 1483449 Joined.cell180.2 h.o180 h.l180 h.r180
  have a1 : OnePlusTwoGRH.BGap.Interval 3264505891047526400 3290517890179379200 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P017.row0954 OnePlusTwoGRH.Release.Catalog.P017.row0940 OnePlusTwoGRH.Release.Catalog.P018.row0974
      3264505891047526400 3290517890179379199 3290517890179379199 1487379 1487379 Joined.cell181.2 h.o181 h.l181 h.r181
  have a2 : OnePlusTwoGRH.BGap.Interval 3290517890179379200 3330004104861531750 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P017.row0957 OnePlusTwoGRH.Release.Catalog.P017.row0940 OnePlusTwoGRH.Release.Catalog.P018.row0974
      3290517890179379200 3330004104861531749 3330004104861531749 1493305 1493305 Joined.cell182.2 h.o182 h.l182 h.r182
  have a3 : OnePlusTwoGRH.BGap.Interval 3330004104861531750 3396977786779295009 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P017.row0960 OnePlusTwoGRH.Release.Catalog.P017.row0940 OnePlusTwoGRH.Release.Catalog.P018.row0974
      3330004104861531750 3396977786779295008 3396977786779295008 1499254 1503249 Joined.cell183.2 h.o183 h.l183 h.r183
  have a4 : OnePlusTwoGRH.BGap.Interval 3396977786779295009 3562991259702672083 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P018.row0963 OnePlusTwoGRH.Release.Catalog.P017.row0940 OnePlusTwoGRH.Release.Catalog.P018.row0974
      3396977786779295009 3562991259702672082 3447099546144563068 1505227 1527349 Joined.cell184.2 h.o184 h.l184 h.r184
  have a5 : OnePlusTwoGRH.BGap.Interval 3562991259702672083 3663438193565436063 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P018.row0975 OnePlusTwoGRH.Release.Catalog.P018.row0974 OnePlusTwoGRH.Release.Catalog.P018.row1004
      3562991259702672083 3663438193565436062 3663438193565436062 1529359 1541569 Joined.cell185.2 h.o185 h.l185 h.r185
  have a6 : OnePlusTwoGRH.BGap.Interval 3663438193565436063 3737117965894557276 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P018.row0984 OnePlusTwoGRH.Release.Catalog.P018.row0974 OnePlusTwoGRH.Release.Catalog.P018.row1004
      3663438193565436063 3737117965894557275 3737117965894557275 1547711 1551836 Joined.cell186.2 h.o186 h.l186 h.r186
  have a7 : OnePlusTwoGRH.BGap.Interval 3737117965894557276 3781963381485291962 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P018.row0987 OnePlusTwoGRH.Release.Catalog.P018.row0974 OnePlusTwoGRH.Release.Catalog.P018.row1004
      3737117965894557276 3781963381485291961 3781963381485291961 1553877 1558018 Joined.cell187.2 h.o187 h.l187 h.r187
  have a8 : OnePlusTwoGRH.BGap.Interval 3781963381485291962 3873275105367872851 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P018.row0990 OnePlusTwoGRH.Release.Catalog.P018.row0974 OnePlusTwoGRH.Release.Catalog.P018.row1004
      3781963381485291962 3873275105367872850 3873275105367872850 1560068 1570458 Joined.cell188.2 h.o188 h.l188 h.r188
  have a9 : OnePlusTwoGRH.BGap.Interval 3873275105367872851 4002000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P018.row0996 OnePlusTwoGRH.Release.Catalog.P018.row0974 OnePlusTwoGRH.Release.Catalog.P018.row1004
      3873275105367872851 4001999999999999999 3908622460549840390 1572524 1587666 Joined.cell189.2 h.o189 h.l189 h.r189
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
