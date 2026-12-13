/- Q248 virtual endpoint adapted from OnePlusTwoGRH.Hybrid.PublishedLow.R0112.Switching at 386c0473. -/
import JPriceHybrid
import OnePlusTwoGRH.Hybrid.LowMacros.M0206.Verified
import OnePlusTwoGRH.Hybrid.PublishedLow.R0112.RowProof

namespace OnePlusTwoGRH.Hybrid.PublishedLow.R0112

open Wide

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem joinedVirtualSwitching : GRH → Ideal51.Bound cell :=
  @Ideal51.v_switching_of_payment macroData cell support OnePlusTwoGRH.Hybrid.LowMacros.M0206.verified
    rowZ rowY rowTop supportOK rowLower rowInterval
    rowWheel ((table.logHi : ℝ)/switchTicks) logOK rowLogMin tariffTicks _ prices receipt

end OnePlusTwoGRH.Hybrid.PublishedLow.R0112

namespace Ideal51
open OnePlusTwoGRH

theorem endpoint0112 : GRH → Bound OnePlusTwoGRH.Hybrid.PublishedLow.R0112.cell :=
  OnePlusTwoGRH.Hybrid.PublishedLow.R0112.joinedVirtualSwitching

end Ideal51
