/- Q248 virtual endpoint adapted from OnePlusTwoGRH.Hybrid.PublishedLow.R0568.Switching at 386c0473. -/
import JPriceHybrid
import OnePlusTwoGRH.Hybrid.LowMacros.M1002.Verified
import OnePlusTwoGRH.Hybrid.PublishedLow.R0568.RowProof

namespace OnePlusTwoGRH.Hybrid.PublishedLow.R0568

open Wide

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem joinedVirtualSwitching : GRH → Ideal51.Bound cell :=
  @Ideal51.v_switching_of_payment macroData cell support OnePlusTwoGRH.Hybrid.LowMacros.M1002.verified
    rowZ rowY rowTop supportOK rowLower rowInterval
    rowWheel ((table.logHi : ℝ)/switchTicks) logOK rowLogMin tariffTicks _ prices receipt

end OnePlusTwoGRH.Hybrid.PublishedLow.R0568

namespace Ideal51
open OnePlusTwoGRH

theorem endpoint0568 : GRH → Bound OnePlusTwoGRH.Hybrid.PublishedLow.R0568.cell :=
  OnePlusTwoGRH.Hybrid.PublishedLow.R0568.joinedVirtualSwitching

end Ideal51
