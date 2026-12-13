import JInterval
import JQuick000

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs000 : Prop where
  o000 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0098.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0098.data.ordinaryNum
  l000 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0098.data
  r000 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0098.data
  o001 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0098.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0098.data.ordinaryNum
  l001 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0098.data
  r001 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0104.data
  o002 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0105.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0105.data.ordinaryNum
  l002 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0105.data
  r002 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0105.data
  o003 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0105.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0105.data.ordinaryNum
  l003 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0105.data
  r003 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0111.data
  o004 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0112.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0112.data.ordinaryNum
  l004 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0112.data
  r004 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0112.data
  o005 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0112.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0112.data.ordinaryNum
  l005 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0112.data
  r005 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0118.data
  o006 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0119.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0119.data.ordinaryNum
  l006 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0119.data
  r006 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0119.data
  o007 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0119.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0119.data.ordinaryNum
  l007 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0119.data
  r007 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0125.data
  o008 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0126.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0126.data.ordinaryNum
  l008 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0126.data
  r008 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0126.data
  o009 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P000.row0127.ordinary OnePlusTwoGRH.Release.Catalog.P000.row0127.data.ordinaryNum
  l009 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0126.data
  r009 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P000.row0132.data

theorem page000 (h : Inputs000) : OnePlusTwoGRH.BGap.Interval 2628072000000 13153238385371 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 2628072000000 2759475600000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0098 OnePlusTwoGRH.Release.Catalog.P000.row0098 OnePlusTwoGRH.Release.Catalog.P000.row0098
      2628072000000 2759475599999 0 14027 14027 Joined.cell000.2 h.o000 h.l000 h.r000
  have a1 : OnePlusTwoGRH.BGap.Interval 2759475600000 3626739360000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0098 OnePlusTwoGRH.Release.Catalog.P000.row0098 OnePlusTwoGRH.Release.Catalog.P000.row0104
      2759475600000 3626739359999 3236245148667 14027 15365 Joined.cell001.2 h.o001 h.l001 h.r001
  have a2 : OnePlusTwoGRH.BGap.Interval 3626739360000 3808076328000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0105 OnePlusTwoGRH.Release.Catalog.P000.row0105 OnePlusTwoGRH.Release.Catalog.P000.row0105
      3626739360000 3808076327999 0 15616 15616 Joined.cell002.2 h.o002 h.l002 h.r002
  have a3 : OnePlusTwoGRH.BGap.Interval 3808076328000 5004900316800 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0105 OnePlusTwoGRH.Release.Catalog.P000.row0105 OnePlusTwoGRH.Release.Catalog.P000.row0111
      3808076328000 5004900316799 4459123043696 15616 17106 Joined.cell003.2 h.o003 h.l003 h.r003
  have a4 : OnePlusTwoGRH.BGap.Interval 5004900316800 5255145332640 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0112 OnePlusTwoGRH.Release.Catalog.P000.row0112 OnePlusTwoGRH.Release.Catalog.P000.row0112
      5004900316800 5255145332639 0 17386 17386 Joined.cell004.2 h.o004 h.l004 h.r004
  have a5 : OnePlusTwoGRH.BGap.Interval 5255145332640 6906762437184 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0112 OnePlusTwoGRH.Release.Catalog.P000.row0112 OnePlusTwoGRH.Release.Catalog.P000.row0118
      5255145332640 6906762437183 6165818168654 17386 19044 Joined.cell005.2 h.o005 h.l005 h.r005
  have a6 : OnePlusTwoGRH.BGap.Interval 6906762437184 7252100559043 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0119 OnePlusTwoGRH.Release.Catalog.P000.row0119 OnePlusTwoGRH.Release.Catalog.P000.row0119
      6906762437184 7252100559042 0 19357 19357 Joined.cell006.2 h.o006 h.l006 h.r006
  have a7 : OnePlusTwoGRH.BGap.Interval 7252100559043 9531332163313 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0119 OnePlusTwoGRH.Release.Catalog.P000.row0119 OnePlusTwoGRH.Release.Catalog.P000.row0125
      7252100559043 9531332163312 8495975764192 19357 21203 Joined.cell007.2 h.o007 h.l007 h.r007
  have a8 : OnePlusTwoGRH.BGap.Interval 9531332163313 10007898771478 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0126 OnePlusTwoGRH.Release.Catalog.P000.row0126 OnePlusTwoGRH.Release.Catalog.P000.row0126
      9531332163313 10007898771477 0 21551 21551 Joined.cell008.2 h.o008 h.l008 h.r008
  have a9 : OnePlusTwoGRH.BGap.Interval 10007898771478 13153238385371 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P000.row0127 OnePlusTwoGRH.Release.Catalog.P000.row0126 OnePlusTwoGRH.Release.Catalog.P000.row0132
      10007898771478 13153238385370 11744166492838 21904 23606 Joined.cell009.2 h.o009 h.l009 h.r009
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
