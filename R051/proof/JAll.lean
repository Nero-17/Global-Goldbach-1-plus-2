import JPage000
import JPage001
import JPage002
import JPage003
import JPage004
import JPage005
import JPage006
import JPage007
import JPage008
import JPage009
import JPage010
import JPage011
import JPage012
import JPage013
import JPage014
import JPage015
import JPage016
import JPage017
import JPage018

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Ideal51

structure Inputs : Prop where
  p000 : Inputs000
  p001 : Inputs001
  p002 : Inputs002
  p003 : Inputs003
  p004 : Inputs004
  p005 : Inputs005
  p006 : Inputs006
  p007 : Inputs007
  p008 : Inputs008
  p009 : Inputs009
  p010 : Inputs010
  p011 : Inputs011
  p012 : Inputs012
  p013 : Inputs013
  p014 : Inputs014
  p015 : Inputs015
  p016 : Inputs016
  p017 : Inputs017
  p018 : Inputs018

theorem allIntervals (h : Inputs) : OnePlusTwoGRH.BGap.Interval 2628072000000 4002000000000000000 := by
  have a0 : OnePlusTwoGRH.BGap.Interval 2628072000000 13153238385371 := page000 h.p000
  have a1 : OnePlusTwoGRH.BGap.Interval 13153238385371 37023722705780 := page001 h.p001
  have a2 : OnePlusTwoGRH.BGap.Interval 37023722705780 102500000000000 := page002 h.p002
  have a3 : OnePlusTwoGRH.BGap.Interval 102500000000000 293812123102873 := page003 h.p003
  have a4 : OnePlusTwoGRH.BGap.Interval 293812123102873 564515000000000 := page004 h.p004
  have a5 : OnePlusTwoGRH.BGap.Interval 564515000000000 1011000000000000 := page005 h.p005
  have a6 : OnePlusTwoGRH.BGap.Interval 1011000000000000 1843425820758990 := page006 h.p006
  have a7 : OnePlusTwoGRH.BGap.Interval 1843425820758990 3118406309920000 := page007 h.p007
  have a8 : OnePlusTwoGRH.BGap.Interval 3118406309920000 4622487892120766 := page008 h.p008
  have a9 : OnePlusTwoGRH.BGap.Interval 4622487892120766 7666202880000000 := page009 h.p009
  have a10 : OnePlusTwoGRH.BGap.Interval 7666202880000000 17000000000000000 := page010 h.p010
  have a11 : OnePlusTwoGRH.BGap.Interval 17000000000000000 48797943759199788 := page011 h.p011
  have a12 : OnePlusTwoGRH.BGap.Interval 48797943759199788 140000000000000000 := page012 h.p012
  have a13 : OnePlusTwoGRH.BGap.Interval 140000000000000000 336600000000000000 := page013 h.p013
  have a14 : OnePlusTwoGRH.BGap.Interval 336600000000000000 750000000000000000 := page014 h.p014
  have a15 : OnePlusTwoGRH.BGap.Interval 750000000000000000 1315931779235840000 := page015 h.p015
  have a16 : OnePlusTwoGRH.BGap.Interval 1315931779235840000 2184944025600000000 := page016 h.p016
  have a17 : OnePlusTwoGRH.BGap.Interval 2184944025600000000 3238699520367308800 := page017 h.p017
  have a18 : OnePlusTwoGRH.BGap.Interval 3238699520367308800 4002000000000000000 := page018 h.p018
  have s1 := OnePlusTwoGRH.BGap.join a0 a1 (by decide +kernel)
  have s2 := OnePlusTwoGRH.BGap.join s1 a2 (by decide +kernel)
  have s3 := OnePlusTwoGRH.BGap.join s2 a3 (by decide +kernel)
  have s4 := OnePlusTwoGRH.BGap.join s3 a4 (by decide +kernel)
  have s5 := OnePlusTwoGRH.BGap.join s4 a5 (by decide +kernel)
  have s6 := OnePlusTwoGRH.BGap.join s5 a6 (by decide +kernel)
  have s7 := OnePlusTwoGRH.BGap.join s6 a7 (by decide +kernel)
  have s8 := OnePlusTwoGRH.BGap.join s7 a8 (by decide +kernel)
  have s9 := OnePlusTwoGRH.BGap.join s8 a9 (by decide +kernel)
  have s10 := OnePlusTwoGRH.BGap.join s9 a10 (by decide +kernel)
  have s11 := OnePlusTwoGRH.BGap.join s10 a11 (by decide +kernel)
  have s12 := OnePlusTwoGRH.BGap.join s11 a12 (by decide +kernel)
  have s13 := OnePlusTwoGRH.BGap.join s12 a13 (by decide +kernel)
  have s14 := OnePlusTwoGRH.BGap.join s13 a14 (by decide +kernel)
  have s15 := OnePlusTwoGRH.BGap.join s14 a15 (by decide +kernel)
  have s16 := OnePlusTwoGRH.BGap.join s15 a16 (by decide +kernel)
  have s17 := OnePlusTwoGRH.BGap.join s16 a17 (by decide +kernel)
  have s18 := OnePlusTwoGRH.BGap.join s17 a18 (by decide +kernel)
  exact s18

end Ideal51
