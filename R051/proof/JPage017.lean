import JInterval
import JQuick017

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs017 : Prop where
  o170 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0895.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0895.data.ordinaryNum
  l170 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0890.data
  r170 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0908.data
  o171 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0898.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0898.data.ordinaryNum
  l171 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0890.data
  r171 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0908.data
  o172 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0901.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0901.data.ordinaryNum
  l172 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0890.data
  r172 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0908.data
  o173 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P016.row0910.ordinary OnePlusTwoGRH.Release.Catalog.P016.row0910.data.ordinaryNum
  l173 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0908.data
  r173 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0922.data
  o174 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P017.row0916.ordinary OnePlusTwoGRH.Release.Catalog.P017.row0916.data.ordinaryNum
  l174 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P016.row0908.data
  r174 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0922.data
  o175 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P017.row0925.ordinary OnePlusTwoGRH.Release.Catalog.P017.row0925.data.ordinaryNum
  l175 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0922.data
  r175 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0939.data
  o176 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P017.row0931.ordinary OnePlusTwoGRH.Release.Catalog.P017.row0931.data.ordinaryNum
  l176 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0922.data
  r176 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0939.data
  o177 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P017.row0942.ordinary OnePlusTwoGRH.Release.Catalog.P017.row0942.data.ordinaryNum
  l177 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0940.data
  r177 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0940.data
  o178 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P017.row0942.ordinary OnePlusTwoGRH.Release.Catalog.P017.row0942.data.ordinaryNum
  l178 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0940.data
  r178 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data
  o179 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P017.row0948.ordinary OnePlusTwoGRH.Release.Catalog.P017.row0948.data.ordinaryNum
  l179 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P017.row0940.data
  r179 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P018.row0974.data

theorem page017 (h : Inputs017) : OnePlusTwoGRH.BGap.Interval 2184944025600000000 3238699520367308800 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 2184944025600000000 2219625676800000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0895 OnePlusTwoGRH.Release.Catalog.P016.row0890 OnePlusTwoGRH.Release.Catalog.P016.row0908
      2184944025600000000 2219625676799999999 2219625676799999999 1300988 1304448 Joined.cell170.2 h.o170 h.l170 h.r170
  have a1 : OnePlusTwoGRH.BGap.Interval 2219625676800000000 2272896693043200000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0898 OnePlusTwoGRH.Release.Catalog.P016.row0890 OnePlusTwoGRH.Release.Catalog.P016.row0908
      2219625676800000000 2272896693043199999 2272896693043199999 1311314 1314801 Joined.cell171.2 h.o171 h.l171 h.r171
  have a2 : OnePlusTwoGRH.BGap.Interval 2272896693043200000 2440504240951773678 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0901 OnePlusTwoGRH.Release.Catalog.P016.row0890 OnePlusTwoGRH.Release.Catalog.P016.row0908
      2272896693043200000 2440504240951773677 2347352953730843659 1321721 1346356 Joined.cell172.2 h.o172 h.l172 h.r172
  have a3 : OnePlusTwoGRH.BGap.Interval 2440504240951773678 2579526608359929011 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P016.row0910 OnePlusTwoGRH.Release.Catalog.P016.row0908 OnePlusTwoGRH.Release.Catalog.P017.row0922
      2440504240951773678 2579526608359929010 2579526608359929010 1353443 1371451 Joined.cell173.2 h.o173 h.l173 h.r173
  have a4 : OnePlusTwoGRH.BGap.Interval 2579526608359929011 2725955850730784501 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P017.row0916 OnePlusTwoGRH.Release.Catalog.P016.row0908 OnePlusTwoGRH.Release.Catalog.P017.row0922
      2579526608359929011 2725955850730784500 2673027578566873980 1375012 1396925 Joined.cell174.2 h.o174 h.l174 h.r174
  have a5 : OnePlusTwoGRH.BGap.Interval 2725955850730784501 2858371882135883088 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P017.row0925 OnePlusTwoGRH.Release.Catalog.P017.row0922 OnePlusTwoGRH.Release.Catalog.P017.row0939
      2725955850730784501 2858371882135883087 2858371882135883087 1408012 1419187 Joined.cell175.2 h.o175 h.l175 h.r175
  have a6 : OnePlusTwoGRH.BGap.Interval 2858371882135883088 3100000000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P017.row0931 OnePlusTwoGRH.Release.Catalog.P017.row0922 OnePlusTwoGRH.Release.Catalog.P017.row0939
      2858371882135883088 3099999999999999999 3004640135631688159 1430451 1458100 Joined.cell176.2 h.o176 h.l176 h.r176
  have a7 : OnePlusTwoGRH.BGap.Interval 3100000000000000000 3112400000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P017.row0942 OnePlusTwoGRH.Release.Catalog.P017.row0940 OnePlusTwoGRH.Release.Catalog.P017.row0940
      3100000000000000000 3112399999999999999 0 1463909 1460042 Joined.cell177.2 h.o177 h.l177 h.r177
  have a8 : OnePlusTwoGRH.BGap.Interval 3112400000000000000 3200295968742400000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P017.row0942 OnePlusTwoGRH.Release.Catalog.P017.row0940 OnePlusTwoGRH.Release.Catalog.P018.row0974
      3112400000000000000 3200295968742399999 3200295968742399999 1463909 1473659 Joined.cell178.2 h.o178 h.l178 h.r178
  have a9 : OnePlusTwoGRH.BGap.Interval 3200295968742400000 3238699520367308800 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P017.row0948 OnePlusTwoGRH.Release.Catalog.P017.row0940 OnePlusTwoGRH.Release.Catalog.P018.row0974
      3200295968742400000 3238699520367308799 3238699520367308799 1475597 1479530 Joined.cell179.2 h.o179 h.l179 h.r179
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
