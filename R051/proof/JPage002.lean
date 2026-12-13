import JInterval
import JQuick002

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs002 : Prop where
  o020 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0164.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0164.data.ordinaryNum
  l020 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0163.data
  r020 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0167.data
  o021 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0168.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0168.data.ordinaryNum
  l021 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0168.data
  r021 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0168.data
  o022 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0168.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0168.data.ordinaryNum
  l022 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0168.data
  r022 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0172.data
  o023 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0173.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0173.data.ordinaryNum
  l023 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0172.data
  r023 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0177.data
  o024 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0178.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0178.data.ordinaryNum
  l024 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0178.data
  r024 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0178.data
  o025 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0178.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0178.data.ordinaryNum
  l025 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0178.data
  r025 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0183.data
  o026 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0184.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0184.data.ordinaryNum
  l026 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0183.data
  r026 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0187.data
  o027 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0188.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0188.data.ordinaryNum
  l027 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0188.data
  r027 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0188.data
  o028 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P001.row0189.ordinary OnePlusTwoGRH.Release.Catalog.P001.row0189.data.ordinaryNum
  l028 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P001.row0188.data
  r028 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0194.data
  o029 : Ideal.OrdinaryRay OnePlusTwoGRH.Release.Catalog.P002.row0195.ordinary OnePlusTwoGRH.Release.Catalog.P002.row0195.data.ordinaryNum
  l029 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0195.data
  r029 : OnePlusTwoGRH.GRH → Ideal51.Bound OnePlusTwoGRH.Release.Catalog.P002.row0195.data

theorem page002 (h : Inputs002) : OnePlusTwoGRH.BGap.Interval 37023722705780 102500000000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 37023722705780 42049152000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0164 OnePlusTwoGRH.Release.Catalog.P001.row0163 OnePlusTwoGRH.Release.Catalog.P001.row0167
      37023722705780 42049151999999 40944602603012 33693 34774 Joined.cell020.2 h.o020 h.l020 h.r020
  have a1 : OnePlusTwoGRH.BGap.Interval 42049152000000 43436774016000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0168 OnePlusTwoGRH.Release.Catalog.P001.row0168 OnePlusTwoGRH.Release.Catalog.P001.row0168
      42049152000000 43436774015999 0 35153 35153 Joined.cell021.2 h.o021 h.l021 h.r021
  have a2 : OnePlusTwoGRH.BGap.Interval 43436774016000 49460539529505 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0168 OnePlusTwoGRH.Release.Catalog.P001.row0168 OnePlusTwoGRH.Release.Catalog.P001.row0172
      43436774016000 49460539529504 48187583503624 35153 36708 Joined.cell022.2 h.o022 h.l022 h.r022
  have a3 : OnePlusTwoGRH.BGap.Interval 49460539529505 58027829760000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0173 OnePlusTwoGRH.Release.Catalog.P001.row0172 OnePlusTwoGRH.Release.Catalog.P001.row0177
      49460539529505 58027829759999 55513145452565 37107 38715 Joined.cell023.2 h.o023 h.l023 h.r023
  have a4 : OnePlusTwoGRH.BGap.Interval 58027829760000 59942748142080 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0178 OnePlusTwoGRH.Release.Catalog.P001.row0178 OnePlusTwoGRH.Release.Catalog.P001.row0178
      58027829760000 59942748142079 0 39137 39137 Joined.cell024.2 h.o024 h.l024 h.r024
  have a5 : OnePlusTwoGRH.BGap.Interval 59942748142080 70507977520890 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0178 OnePlusTwoGRH.Release.Catalog.P001.row0178 OnePlusTwoGRH.Release.Catalog.P001.row0183
      59942748142080 70507977520889 67209137988345 39137 41313 Joined.cell025.2 h.o025 h.l025 h.r025
  have a6 : OnePlusTwoGRH.BGap.Interval 70507977520890 80078405068800 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0184 OnePlusTwoGRH.Release.Catalog.P001.row0183 OnePlusTwoGRH.Release.Catalog.P001.row0187
      70507977520890 80078405068799 77920138274869 41762 43103 Joined.cell026.2 h.o026 h.l026 h.r026
  have a7 : OnePlusTwoGRH.BGap.Interval 80078405068800 82720992436070 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0188 OnePlusTwoGRH.Release.Catalog.P001.row0188 OnePlusTwoGRH.Release.Catalog.P001.row0188
      80078405068800 82720992436069 0 43572 43572 Joined.cell027.2 h.o027 h.l027 h.r027
  have a8 : OnePlusTwoGRH.BGap.Interval 82720992436070 100000000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P001.row0189 OnePlusTwoGRH.Release.Catalog.P001.row0188 OnePlusTwoGRH.Release.Catalog.P002.row0194
      82720992436070 99999999999999 93922289590371 44046 46416 Joined.cell028.2 h.o028 h.l028 h.r028
  have a9 : OnePlusTwoGRH.BGap.Interval 100000000000000 102500000000000 :=
    Ideal51.interval OnePlusTwoGRH.Release.Catalog.P002.row0195 OnePlusTwoGRH.Release.Catalog.P002.row0195 OnePlusTwoGRH.Release.Catalog.P002.row0195
      100000000000000 102499999999999 0 46800 46800 Joined.cell029.2 h.o029 h.l029 h.r029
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
