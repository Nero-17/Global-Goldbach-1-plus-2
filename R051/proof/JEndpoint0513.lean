/- Q248 virtual endpoint adapted from OnePlusTwoGRH.Hybrid.PublishedLow.R0513.Switching at 386c0473. -/
import JPriceHybrid
import OnePlusTwoGRH.Hybrid.LowMacros.M1001.Verified
import OnePlusTwoGRH.Hybrid.PublishedLow.R0513.RowProof

namespace OnePlusTwoGRH.Hybrid.PublishedLow.R0513

open Wide

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem joinedVirtualSwitching : GRH → Ideal51.Bound cell :=
  @Ideal51.v_switching_of_payment macroData cell support OnePlusTwoGRH.Hybrid.LowMacros.M1001.verified
    rowZ rowY rowTop supportOK rowLower rowInterval
    rowWheel ((table.logHi : ℝ)/switchTicks) logOK rowLogMin tariffTicks _ prices receipt

end OnePlusTwoGRH.Hybrid.PublishedLow.R0513

namespace Ideal51
open OnePlusTwoGRH

theorem endpoint0513 : GRH → Bound OnePlusTwoGRH.Hybrid.PublishedLow.R0513.cell :=
  OnePlusTwoGRH.Hybrid.PublishedLow.R0513.joinedVirtualSwitching

end Ideal51
