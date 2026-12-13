import JInterval
import JQuick016

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs016 : Prop where
  o160 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0852.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0852.data.ordinaryNum
  l160 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0843.data
  r160 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0857.data
  o161 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0860.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0860.data.ordinaryNum
  l161 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0858.data
  r161 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0858.data
  o162 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P015.row0860.ordinary OnePlusTwoGRH.Release.Catalog.P015.row0860.data.ordinaryNum
  l162 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0858.data
  r162 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0868.data
  o163 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0866.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0866.data.ordinaryNum
  l163 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P015.row0858.data
  r163 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0868.data
  o164 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0869.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0869.data.ordinaryNum
  l164 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0868.data
  r164 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0878.data
  o165 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0875.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0875.data.ordinaryNum
  l165 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0868.data
  r165 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0878.data
  o166 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0881.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0881.data.ordinaryNum
  l166 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0878.data
  r166 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0889.data
  o167 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0887.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0887.data.ordinaryNum
  l167 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0878.data
  r167 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0889.data
  o168 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0892.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0892.data.ordinaryNum
  l168 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0890.data
  r168 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0890.data
  o169 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0892.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0892.data.ordinaryNum
  l169 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0890.data
  r169 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0908.data

theorem page016 (h : Inputs016) : OnePlusTwoGRH.BGap.Interval 1315931779235840000 2184944025600000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 1315931779235840000 1450000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0852 OnePlusTwoGRH.Release.Catalog.P015.row0843 OnePlusTwoGRH.Release.Catalog.P015.row0857
      1315931779235840000 1449999999999999999 1370119620891950126 1110254 1131852 Joined.cell160.2 h.o160 h.l160 h.r160
  have a1 : OnePlusTwoGRH.BGap.Interval 1450000000000000000 1467400000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0860 OnePlusTwoGRH.Release.Catalog.P015.row0858 OnePlusTwoGRH.Release.Catalog.P015.row0858
      1450000000000000000 1467399999999999999 0 1145274 1136361 Joined.cell161.2 h.o161 h.l161 h.r161
  have a2 : OnePlusTwoGRH.BGap.Interval 1467400000000000000 1574954550400000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P015.row0860 OnePlusTwoGRH.Release.Catalog.P015.row0858 OnePlusTwoGRH.Release.Catalog.P016.row0868
      1467400000000000000 1574954550399999999 1574954550399999999 1145274 1163473 Joined.cell162.2 h.o162 h.l162 h.r162
  have a3 : OnePlusTwoGRH.BGap.Interval 1574954550400000000 1651232749184972800 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0866 OnePlusTwoGRH.Release.Catalog.P015.row0858 OnePlusTwoGRH.Release.Catalog.P016.row0868
      1574954550400000000 1651232749184972799 1615968338306425836 1172598 1181960 Joined.cell163.2 h.o163 h.l163 h.r163
  have a4 : OnePlusTwoGRH.BGap.Interval 1651232749184972800 1730480776891955200 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0869 OnePlusTwoGRH.Release.Catalog.P016.row0868 OnePlusTwoGRH.Release.Catalog.P016.row0878
      1651232749184972800 1730480776891955199 1730480776891955199 1186504 1200574 Joined.cell164.2 h.o164 h.l164 h.r164
  have a5 : OnePlusTwoGRH.BGap.Interval 1730480776891955200 1857318095915027948 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0875 OnePlusTwoGRH.Release.Catalog.P016.row0868 OnePlusTwoGRH.Release.Catalog.P016.row0878
      1730480776891955200 1857318095915027947 1816684904721954328 1214812 1229218 Joined.cell165.2 h.o165 h.l165 h.r165
  have a6 : OnePlusTwoGRH.BGap.Interval 1857318095915027948 2017373508070094426 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0881 OnePlusTwoGRH.Release.Catalog.P016.row0878 OnePlusTwoGRH.Release.Catalog.P016.row0889
      1857318095915027948 2017373508070094425 2017373508070094425 1243795 1263559 Joined.cell166.2 h.o166 h.l166 h.r166
  have a7 : OnePlusTwoGRH.BGap.Interval 2017373508070094426 2100000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0887 OnePlusTwoGRH.Release.Catalog.P016.row0878 OnePlusTwoGRH.Release.Catalog.P016.row0889
      2017373508070094426 2099999999999999999 2044594870308419505 1273470 1280580 Joined.cell167.2 h.o167 h.l167 h.r167
  have a8 : OnePlusTwoGRH.BGap.Interval 2100000000000000000 2116800000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0892 OnePlusTwoGRH.Release.Catalog.P016.row0890 OnePlusTwoGRH.Release.Catalog.P016.row0890
      2100000000000000000 2116799999999999999 0 1290743 1283985 Joined.cell168.2 h.o168 h.l168 h.r168
  have a9 : OnePlusTwoGRH.BGap.Interval 2116800000000000000 2184944025600000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0892 OnePlusTwoGRH.Release.Catalog.P016.row0890 OnePlusTwoGRH.Release.Catalog.P016.row0908
      2116800000000000000 2184944025599999999 2184944025599999999 1290743 1297618 Joined.cell169.2 h.o169 h.l169 h.r169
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
