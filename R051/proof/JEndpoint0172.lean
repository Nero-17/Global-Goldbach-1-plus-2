/- Q248 virtual endpoint adapted from OnePlusTwoGRH.Hybrid.PublishedLow.R0172.Switching at 386c0473. -/
import JPriceHybrid
import OnePlusTwoGRH.Hybrid.LowMacros.M0304.Verified
import OnePlusTwoGRH.Hybrid.PublishedLow.R0172.RowProof

namespace OnePlusTwoGRH.Hybrid.PublishedLow.R0172

open Wide

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem joinedVirtualSwitching : GRH → Ideal51.Bound cell :=
  @Ideal51.v_switching_of_payment macroData cell support OnePlusTwoGRH.Hybrid.LowMacros.M0304.verified
    rowZ rowY rowTop supportOK rowLower rowInterval
    rowWheel ((table.logHi : ℝ)/switchTicks) logOK rowLogMin tariffTicks _ prices receipt

end OnePlusTwoGRH.Hybrid.PublishedLow.R0172

namespace Ideal51
open OnePlusTwoGRH

theorem endpoint0172 : GRH → Bound OnePlusTwoGRH.Hybrid.PublishedLow.R0172.cell :=
  OnePlusTwoGRH.Hybrid.PublishedLow.R0172.joinedVirtualSwitching

end Ideal51
