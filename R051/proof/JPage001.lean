import JInterval
import JQuick001

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs001 : Prop where
  o010 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0133.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0133.data.ordinaryNum
  l010 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0133.data
  r010 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0133.data
  o011 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0133.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0133.data.ordinaryNum
  l011 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0133.data
  r011 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0137.data
  o012 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0138.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0138.data.ordinaryNum
  l012 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0138.data
  r012 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0138.data
  o013 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0139.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0139.data.ordinaryNum
  l013 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0138.data
  r013 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0145.data
  o014 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0139.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0139.data.ordinaryNum
  l014 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0145.data
  r014 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0147.data
  o015 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0148.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0148.data.ordinaryNum
  l015 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0148.data
  r015 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0148.data
  o016 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0148.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0148.data.ordinaryNum
  l016 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0148.data
  r016 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0153.data
  o017 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0154.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0154.data.ordinaryNum
  l017 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0153.data
  r017 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0157.data
  o018 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0158.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0158.data.ordinaryNum
  l018 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0158.data
  r018 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0158.data
  o019 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0158.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0158.data.ordinaryNum
  l019 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0158.data
  r019 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0163.data

theorem page001 (h : Inputs001) : OnePlusTwoGRH.BGap.Interval 13153238385371 37023722705780 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 13153238385371 13810900304639 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0133 OnePlusTwoGRH.Release.Catalog.P000.row0133 OnePlusTwoGRH.Release.Catalog.P000.row0133
      13153238385371 13810900304638 0 23993 23993 Joined.cell010.2 h.o010 h.l010 h.r010
  have a1 : OnePlusTwoGRH.BGap.Interval 13810900304639 16000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0133 OnePlusTwoGRH.Release.Catalog.P000.row0133 OnePlusTwoGRH.Release.Catalog.P000.row0137
      13810900304639 15999999999999 15311078060072 23993 25199 Joined.cell011.2 h.o011 h.l011 h.r011
  have a2 : OnePlusTwoGRH.BGap.Interval 16000000000000 16528000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0138 OnePlusTwoGRH.Release.Catalog.P000.row0138 OnePlusTwoGRH.Release.Catalog.P000.row0138
      16000000000000 16527999999999 0 25473 25473 Joined.cell012.2 h.o012 h.l012 h.r012
  have a3 : OnePlusTwoGRH.BGap.Interval 16528000000000 20745435432886 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0139 OnePlusTwoGRH.Release.Catalog.P000.row0138 OnePlusTwoGRH.Release.Catalog.P000.row0145
      16528000000000 20745435432885 19060662858450 25750 27478 Joined.cell013.2 h.o013 h.l013 h.r013
  have a4 : OnePlusTwoGRH.BGap.Interval 20745435432886 22080000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0139 OnePlusTwoGRH.Release.Catalog.P000.row0145 OnePlusTwoGRH.Release.Catalog.P001.row0147
      20745435432886 22079999999999 22079999999999 25750 28055 Joined.cell014.2 h.o014 h.l014 h.r014
  have a5 : OnePlusTwoGRH.BGap.Interval 22080000000000 22808640000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0148 OnePlusTwoGRH.Release.Catalog.P001.row0148 OnePlusTwoGRH.Release.Catalog.P001.row0148
      22080000000000 22808639999999 0 28360 28360 Joined.cell015.2 h.o015 h.l015 h.r015
  have a6 : OnePlusTwoGRH.BGap.Interval 22808640000000 26828784569406 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0148 OnePlusTwoGRH.Release.Catalog.P001.row0148 OnePlusTwoGRH.Release.Catalog.P001.row0153
      22808640000000 26828784569405 25677343193810 28360 29937 Joined.cell016.2 h.o016 h.l016 h.r016
  have a7 : OnePlusTwoGRH.BGap.Interval 26828784569406 30470400000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0154 OnePlusTwoGRH.Release.Catalog.P001.row0153 OnePlusTwoGRH.Release.Catalog.P001.row0157
      26828784569406 30470399999999 29713372839734 30263 31234 Joined.cell017.2 h.o017 h.l017 h.r017
  have a8 : OnePlusTwoGRH.BGap.Interval 30470400000000 31475923200000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0158 OnePlusTwoGRH.Release.Catalog.P001.row0158 OnePlusTwoGRH.Release.Catalog.P001.row0158
      30470400000000 31475923199999 0 31574 31574 Joined.cell018.2 h.o018 h.l018 h.r018
  have a9 : OnePlusTwoGRH.BGap.Interval 31475923200000 37023722705780 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0158 OnePlusTwoGRH.Release.Catalog.P001.row0158 OnePlusTwoGRH.Release.Catalog.P001.row0163
      31475923200000 37023722705779 35302790192332 31574 33330 Joined.cell019.2 h.o019 h.l019 h.r019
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
