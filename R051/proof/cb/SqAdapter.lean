import SqLight
import FiniteG3.Row17.Witness
import FiniteG3.Row19.Witness
import FiniteG3.Row23.Witness
import FiniteG3.Row181.Witness
import FiniteG3.Row29.Witness
import FiniteG3.Row37.Witness
import FiniteG3.Row41.Witness
import FiniteG3.Row43.Witness
import FiniteG3.Row31.Witness
import FiniteG3.Row47.Witness
import FiniteG3.Row53.Witness
import FiniteG3.Row67.Witness

namespace Q248Pilot

open FiniteG3

set_option maxHeartbeats 0

private noncomputable def certifiedRow17 : WheelRowInput 17 1217569 611011993 := by
  have hhead : BudgetOn FiniteG3.Row17.Table.bits tableWidth 17 17 splitPrime 611011993 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B00.budget FiniteG3.Row17.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B03.budget FiniteG3.Row17.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B05.budget FiniteG3.Row17.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B08.budget FiniteG3.Row17.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B10.budget FiniteG3.Row17.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B13.budget FiniteG3.Row17.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B15.budget FiniteG3.Row17.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B18.budget FiniteG3.Row17.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B20.budget FiniteG3.Row17.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B23.budget FiniteG3.Row17.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B25.budget FiniteG3.Row17.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B28.budget FiniteG3.Row17.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B30.budget FiniteG3.Row17.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B33.budget FiniteG3.Row17.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B35.budget FiniteG3.Row17.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B38.budget FiniteG3.Row17.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B40.budget FiniteG3.Row17.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B43.budget FiniteG3.Row17.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B45.budget FiniteG3.Row17.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B48.budget FiniteG3.Row17.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B50.budget FiniteG3.Row17.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B53.budget FiniteG3.Row17.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B55.budget FiniteG3.Row17.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B58.budget FiniteG3.Row17.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B60.budget FiniteG3.Row17.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B63.budget FiniteG3.Row17.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B65.budget FiniteG3.Row17.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B68.budget FiniteG3.Row17.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B70.budget FiniteG3.Row17.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B73.budget FiniteG3.Row17.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B76.budget FiniteG3.Row17.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row17.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row17.B79.budget FiniteG3.Row17.B80.budget)))))))
  exact ⟨FiniteG3.Row17.Table.bits, FiniteG3.Row17.Sift.bitsExact,
    FiniteG3.Row17.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row17.Table.bits 17⟩

private noncomputable def certifiedRow19 : WheelRowInput 19 1216960 610689557 := by
  have hhead : BudgetOn FiniteG3.Row19.Table.bits tableWidth 19 17 splitPrime 610689557 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B00.budget FiniteG3.Row19.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B03.budget FiniteG3.Row19.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B05.budget FiniteG3.Row19.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B08.budget FiniteG3.Row19.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B10.budget FiniteG3.Row19.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B13.budget FiniteG3.Row19.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B15.budget FiniteG3.Row19.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B18.budget FiniteG3.Row19.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B20.budget FiniteG3.Row19.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B23.budget FiniteG3.Row19.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B25.budget FiniteG3.Row19.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B28.budget FiniteG3.Row19.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B30.budget FiniteG3.Row19.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B33.budget FiniteG3.Row19.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B35.budget FiniteG3.Row19.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B38.budget FiniteG3.Row19.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B40.budget FiniteG3.Row19.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B43.budget FiniteG3.Row19.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B45.budget FiniteG3.Row19.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B48.budget FiniteG3.Row19.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B50.budget FiniteG3.Row19.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B53.budget FiniteG3.Row19.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B55.budget FiniteG3.Row19.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B58.budget FiniteG3.Row19.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B60.budget FiniteG3.Row19.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B63.budget FiniteG3.Row19.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B65.budget FiniteG3.Row19.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B68.budget FiniteG3.Row19.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B70.budget FiniteG3.Row19.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B73.budget FiniteG3.Row19.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B76.budget FiniteG3.Row19.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row19.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row19.B79.budget FiniteG3.Row19.B80.budget)))))))
  exact ⟨FiniteG3.Row19.Table.bits, FiniteG3.Row19.Sift.bitsExact,
    FiniteG3.Row19.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row19.Table.bits 19⟩

private noncomputable def certifiedRow23 : WheelRowInput 23 1217272 610754572 := by
  have hhead : BudgetOn FiniteG3.Row23.Table.bits tableWidth 23 17 splitPrime 610754572 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B00.budget FiniteG3.Row23.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B03.budget FiniteG3.Row23.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B05.budget FiniteG3.Row23.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B08.budget FiniteG3.Row23.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B10.budget FiniteG3.Row23.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B13.budget FiniteG3.Row23.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B15.budget FiniteG3.Row23.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B18.budget FiniteG3.Row23.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B20.budget FiniteG3.Row23.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B23.budget FiniteG3.Row23.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B25.budget FiniteG3.Row23.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B28.budget FiniteG3.Row23.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B30.budget FiniteG3.Row23.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B33.budget FiniteG3.Row23.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B35.budget FiniteG3.Row23.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B38.budget FiniteG3.Row23.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B40.budget FiniteG3.Row23.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B43.budget FiniteG3.Row23.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B45.budget FiniteG3.Row23.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B48.budget FiniteG3.Row23.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B50.budget FiniteG3.Row23.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B53.budget FiniteG3.Row23.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B55.budget FiniteG3.Row23.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B58.budget FiniteG3.Row23.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B60.budget FiniteG3.Row23.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B63.budget FiniteG3.Row23.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B65.budget FiniteG3.Row23.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B68.budget FiniteG3.Row23.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B70.budget FiniteG3.Row23.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B73.budget FiniteG3.Row23.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B76.budget FiniteG3.Row23.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row23.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row23.B79.budget FiniteG3.Row23.B80.budget)))))))
  exact ⟨FiniteG3.Row23.Table.bits, FiniteG3.Row23.Sift.bitsExact,
    FiniteG3.Row23.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row23.Table.bits 23⟩

private noncomputable def certifiedRow181 : WheelRowInput 181 1216826 610592363 := by
  have hhead : BudgetOn FiniteG3.Row181.Table.bits tableWidth 181 17 splitPrime 610592363 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B00.budget FiniteG3.Row181.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B03.budget FiniteG3.Row181.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B05.budget FiniteG3.Row181.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B08.budget FiniteG3.Row181.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B10.budget FiniteG3.Row181.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B13.budget FiniteG3.Row181.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B15.budget FiniteG3.Row181.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B18.budget FiniteG3.Row181.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B20.budget FiniteG3.Row181.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B23.budget FiniteG3.Row181.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B25.budget FiniteG3.Row181.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B28.budget FiniteG3.Row181.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B30.budget FiniteG3.Row181.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B33.budget FiniteG3.Row181.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B35.budget FiniteG3.Row181.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B38.budget FiniteG3.Row181.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B40.budget FiniteG3.Row181.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B43.budget FiniteG3.Row181.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B45.budget FiniteG3.Row181.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B48.budget FiniteG3.Row181.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B50.budget FiniteG3.Row181.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B53.budget FiniteG3.Row181.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B55.budget FiniteG3.Row181.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B58.budget FiniteG3.Row181.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B60.budget FiniteG3.Row181.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B63.budget FiniteG3.Row181.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B65.budget FiniteG3.Row181.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B68.budget FiniteG3.Row181.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B70.budget FiniteG3.Row181.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B73.budget FiniteG3.Row181.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B76.budget FiniteG3.Row181.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row181.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row181.B79.budget FiniteG3.Row181.B80.budget)))))))
  exact ⟨FiniteG3.Row181.Table.bits, FiniteG3.Row181.Sift.bitsExact,
    FiniteG3.Row181.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row181.Table.bits 181⟩

private noncomputable def certifiedRow29 : WheelRowInput 29 1217392 611074899 := by
  have hhead : BudgetOn FiniteG3.Row29.Table.bits tableWidth 29 17 splitPrime 611074899 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B00.budget FiniteG3.Row29.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B03.budget FiniteG3.Row29.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B05.budget FiniteG3.Row29.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B08.budget FiniteG3.Row29.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B10.budget FiniteG3.Row29.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B13.budget FiniteG3.Row29.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B15.budget FiniteG3.Row29.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B18.budget FiniteG3.Row29.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B20.budget FiniteG3.Row29.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B23.budget FiniteG3.Row29.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B25.budget FiniteG3.Row29.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B28.budget FiniteG3.Row29.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B30.budget FiniteG3.Row29.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B33.budget FiniteG3.Row29.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B35.budget FiniteG3.Row29.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B38.budget FiniteG3.Row29.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B40.budget FiniteG3.Row29.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B43.budget FiniteG3.Row29.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B45.budget FiniteG3.Row29.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B48.budget FiniteG3.Row29.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B50.budget FiniteG3.Row29.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B53.budget FiniteG3.Row29.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B55.budget FiniteG3.Row29.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B58.budget FiniteG3.Row29.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B60.budget FiniteG3.Row29.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B63.budget FiniteG3.Row29.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B65.budget FiniteG3.Row29.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B68.budget FiniteG3.Row29.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B70.budget FiniteG3.Row29.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B73.budget FiniteG3.Row29.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B76.budget FiniteG3.Row29.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row29.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B79.budget FiniteG3.Row29.B80.budget)))))))
  exact ⟨FiniteG3.Row29.Table.bits, FiniteG3.Row29.Sift.bitsExact,
    FiniteG3.Row29.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row29.Table.bits 29⟩

private noncomputable def certifiedRow37 : WheelRowInput 37 1217484 610905639 := by
  have hhead : BudgetOn FiniteG3.Row37.Table.bits tableWidth 37 17 splitPrime 610905639 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B00.budget FiniteG3.Row37.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B03.budget FiniteG3.Row37.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B05.budget FiniteG3.Row37.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B08.budget FiniteG3.Row37.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B10.budget FiniteG3.Row37.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B13.budget FiniteG3.Row37.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B15.budget FiniteG3.Row37.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B18.budget FiniteG3.Row37.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B20.budget FiniteG3.Row37.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B23.budget FiniteG3.Row37.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B25.budget FiniteG3.Row37.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B28.budget FiniteG3.Row37.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B30.budget FiniteG3.Row37.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B33.budget FiniteG3.Row37.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B35.budget FiniteG3.Row37.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B38.budget FiniteG3.Row37.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B40.budget FiniteG3.Row37.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B43.budget FiniteG3.Row37.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B45.budget FiniteG3.Row37.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B48.budget FiniteG3.Row37.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B50.budget FiniteG3.Row37.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B53.budget FiniteG3.Row37.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B55.budget FiniteG3.Row37.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B58.budget FiniteG3.Row37.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B60.budget FiniteG3.Row37.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B63.budget FiniteG3.Row37.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B65.budget FiniteG3.Row37.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B68.budget FiniteG3.Row37.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B70.budget FiniteG3.Row37.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B73.budget FiniteG3.Row37.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B76.budget FiniteG3.Row37.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row37.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row37.B79.budget FiniteG3.Row37.B80.budget)))))))
  exact ⟨FiniteG3.Row37.Table.bits, FiniteG3.Row37.Sift.bitsExact,
    FiniteG3.Row37.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row37.Table.bits 37⟩

private noncomputable def certifiedRow41 : WheelRowInput 41 1217022 610756338 := by
  have hhead : BudgetOn FiniteG3.Row41.Table.bits tableWidth 41 17 splitPrime 610756338 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B00.budget FiniteG3.Row41.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B03.budget FiniteG3.Row41.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B05.budget FiniteG3.Row41.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B08.budget FiniteG3.Row41.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B10.budget FiniteG3.Row41.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B13.budget FiniteG3.Row41.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B15.budget FiniteG3.Row41.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B18.budget FiniteG3.Row41.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B20.budget FiniteG3.Row41.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B23.budget FiniteG3.Row41.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B25.budget FiniteG3.Row41.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B28.budget FiniteG3.Row41.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B30.budget FiniteG3.Row41.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B33.budget FiniteG3.Row41.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B35.budget FiniteG3.Row41.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B38.budget FiniteG3.Row41.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B40.budget FiniteG3.Row41.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B43.budget FiniteG3.Row41.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B45.budget FiniteG3.Row41.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B48.budget FiniteG3.Row41.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B50.budget FiniteG3.Row41.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B53.budget FiniteG3.Row41.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B55.budget FiniteG3.Row41.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B58.budget FiniteG3.Row41.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B60.budget FiniteG3.Row41.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B63.budget FiniteG3.Row41.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B65.budget FiniteG3.Row41.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B68.budget FiniteG3.Row41.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B70.budget FiniteG3.Row41.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B73.budget FiniteG3.Row41.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B76.budget FiniteG3.Row41.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row41.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row41.B79.budget FiniteG3.Row41.B80.budget)))))))
  exact ⟨FiniteG3.Row41.Table.bits, FiniteG3.Row41.Sift.bitsExact,
    FiniteG3.Row41.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row41.Table.bits 41⟩

private noncomputable def certifiedRow43 : WheelRowInput 43 1218235 611436318 := by
  have hhead : BudgetOn FiniteG3.Row43.Table.bits tableWidth 43 17 splitPrime 611436318 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B00.budget FiniteG3.Row43.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B03.budget FiniteG3.Row43.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B05.budget FiniteG3.Row43.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B08.budget FiniteG3.Row43.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B10.budget FiniteG3.Row43.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B13.budget FiniteG3.Row43.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B15.budget FiniteG3.Row43.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B18.budget FiniteG3.Row43.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B20.budget FiniteG3.Row43.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B23.budget FiniteG3.Row43.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B25.budget FiniteG3.Row43.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B28.budget FiniteG3.Row43.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B30.budget FiniteG3.Row43.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B33.budget FiniteG3.Row43.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B35.budget FiniteG3.Row43.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B38.budget FiniteG3.Row43.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B40.budget FiniteG3.Row43.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B43.budget FiniteG3.Row43.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B45.budget FiniteG3.Row43.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B48.budget FiniteG3.Row43.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B50.budget FiniteG3.Row43.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B53.budget FiniteG3.Row43.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B55.budget FiniteG3.Row43.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B58.budget FiniteG3.Row43.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B60.budget FiniteG3.Row43.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B63.budget FiniteG3.Row43.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B65.budget FiniteG3.Row43.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B68.budget FiniteG3.Row43.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B70.budget FiniteG3.Row43.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B73.budget FiniteG3.Row43.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B76.budget FiniteG3.Row43.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row43.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row43.B79.budget FiniteG3.Row43.B80.budget)))))))
  exact ⟨FiniteG3.Row43.Table.bits, FiniteG3.Row43.Sift.bitsExact,
    FiniteG3.Row43.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row43.Table.bits 43⟩

private noncomputable def certifiedRow31 : WheelRowInput 31 1217006 610698194 := by
  have hhead : BudgetOn FiniteG3.Row31.Table.bits tableWidth 31 17 splitPrime 610698194 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B00.budget FiniteG3.Row31.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B03.budget FiniteG3.Row31.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B05.budget FiniteG3.Row31.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B08.budget FiniteG3.Row31.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B10.budget FiniteG3.Row31.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B13.budget FiniteG3.Row31.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B15.budget FiniteG3.Row31.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B18.budget FiniteG3.Row31.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B20.budget FiniteG3.Row31.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B23.budget FiniteG3.Row31.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B25.budget FiniteG3.Row31.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B28.budget FiniteG3.Row31.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B30.budget FiniteG3.Row31.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B33.budget FiniteG3.Row31.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B35.budget FiniteG3.Row31.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B38.budget FiniteG3.Row31.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B40.budget FiniteG3.Row31.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B43.budget FiniteG3.Row31.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B45.budget FiniteG3.Row31.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B48.budget FiniteG3.Row31.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B50.budget FiniteG3.Row31.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B53.budget FiniteG3.Row31.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B55.budget FiniteG3.Row31.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B58.budget FiniteG3.Row31.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B60.budget FiniteG3.Row31.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B63.budget FiniteG3.Row31.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B65.budget FiniteG3.Row31.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B68.budget FiniteG3.Row31.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B70.budget FiniteG3.Row31.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B73.budget FiniteG3.Row31.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B76.budget FiniteG3.Row31.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row31.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row31.B79.budget FiniteG3.Row31.B80.budget)))))))
  exact ⟨FiniteG3.Row31.Table.bits, FiniteG3.Row31.Sift.bitsExact,
    FiniteG3.Row31.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row31.Table.bits 31⟩

private noncomputable def certifiedRow47 : WheelRowInput 47 1218330 611393282 := by
  have hhead : BudgetOn FiniteG3.Row47.Table.bits tableWidth 47 17 splitPrime 611393282 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B00.budget FiniteG3.Row47.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B03.budget FiniteG3.Row47.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B05.budget FiniteG3.Row47.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B08.budget FiniteG3.Row47.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B10.budget FiniteG3.Row47.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B13.budget FiniteG3.Row47.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B15.budget FiniteG3.Row47.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B18.budget FiniteG3.Row47.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B20.budget FiniteG3.Row47.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B23.budget FiniteG3.Row47.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B25.budget FiniteG3.Row47.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B28.budget FiniteG3.Row47.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B30.budget FiniteG3.Row47.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B33.budget FiniteG3.Row47.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B35.budget FiniteG3.Row47.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B38.budget FiniteG3.Row47.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B40.budget FiniteG3.Row47.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B43.budget FiniteG3.Row47.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B45.budget FiniteG3.Row47.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B48.budget FiniteG3.Row47.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B50.budget FiniteG3.Row47.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B53.budget FiniteG3.Row47.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B55.budget FiniteG3.Row47.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B58.budget FiniteG3.Row47.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B60.budget FiniteG3.Row47.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B63.budget FiniteG3.Row47.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B65.budget FiniteG3.Row47.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B68.budget FiniteG3.Row47.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B70.budget FiniteG3.Row47.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B73.budget FiniteG3.Row47.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B76.budget FiniteG3.Row47.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row47.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row47.B79.budget FiniteG3.Row47.B80.budget)))))))
  exact ⟨FiniteG3.Row47.Table.bits, FiniteG3.Row47.Sift.bitsExact,
    FiniteG3.Row47.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row47.Table.bits 47⟩

private noncomputable def certifiedRow53 : WheelRowInput 53 1217551 611155984 := by
  have hhead : BudgetOn FiniteG3.Row53.Table.bits tableWidth 53 17 splitPrime 611155984 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B00.budget FiniteG3.Row53.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B03.budget FiniteG3.Row53.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B05.budget FiniteG3.Row53.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B08.budget FiniteG3.Row53.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B10.budget FiniteG3.Row53.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B13.budget FiniteG3.Row53.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B15.budget FiniteG3.Row53.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B18.budget FiniteG3.Row53.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B20.budget FiniteG3.Row53.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B23.budget FiniteG3.Row53.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B25.budget FiniteG3.Row53.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B28.budget FiniteG3.Row53.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B30.budget FiniteG3.Row53.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B33.budget FiniteG3.Row53.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B35.budget FiniteG3.Row53.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B38.budget FiniteG3.Row53.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B40.budget FiniteG3.Row53.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B43.budget FiniteG3.Row53.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B45.budget FiniteG3.Row53.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B48.budget FiniteG3.Row53.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B50.budget FiniteG3.Row53.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B53.budget FiniteG3.Row53.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B55.budget FiniteG3.Row53.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B58.budget FiniteG3.Row53.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B60.budget FiniteG3.Row53.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B63.budget FiniteG3.Row53.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B65.budget FiniteG3.Row53.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B68.budget FiniteG3.Row53.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B70.budget FiniteG3.Row53.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B73.budget FiniteG3.Row53.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B76.budget FiniteG3.Row53.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row53.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row53.B79.budget FiniteG3.Row53.B80.budget)))))))
  exact ⟨FiniteG3.Row53.Table.bits, FiniteG3.Row53.Sift.bitsExact,
    FiniteG3.Row53.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row53.Table.bits 53⟩

private noncomputable def certifiedRow67 : WheelRowInput 67 1217105 610887261 := by
  have hhead : BudgetOn FiniteG3.Row67.Table.bits tableWidth 67 17 splitPrime 610887261 :=
    (BudgetOn.join (by decide) (by decide)
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B00.budget FiniteG3.Row67.B01.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B02.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B03.budget FiniteG3.Row67.B04.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B05.budget FiniteG3.Row67.B06.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B07.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B08.budget FiniteG3.Row67.B09.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B10.budget FiniteG3.Row67.B11.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B12.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B13.budget FiniteG3.Row67.B14.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B15.budget FiniteG3.Row67.B16.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B17.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B18.budget FiniteG3.Row67.B19.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B20.budget FiniteG3.Row67.B21.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B22.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B23.budget FiniteG3.Row67.B24.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B25.budget FiniteG3.Row67.B26.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B27.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B28.budget FiniteG3.Row67.B29.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B30.budget FiniteG3.Row67.B31.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B32.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B33.budget FiniteG3.Row67.B34.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B35.budget FiniteG3.Row67.B36.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B37.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B38.budget FiniteG3.Row67.B39.budget))))))
      (BudgetOn.join (by decide) (by decide)
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B40.budget FiniteG3.Row67.B41.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B42.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B43.budget FiniteG3.Row67.B44.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B45.budget FiniteG3.Row67.B46.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B47.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B48.budget FiniteG3.Row67.B49.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B50.budget FiniteG3.Row67.B51.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B52.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B53.budget FiniteG3.Row67.B54.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B55.budget FiniteG3.Row67.B56.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B57.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B58.budget FiniteG3.Row67.B59.budget)))))
        (BudgetOn.join (by decide) (by decide)
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B60.budget FiniteG3.Row67.B61.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B62.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B63.budget FiniteG3.Row67.B64.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B65.budget FiniteG3.Row67.B66.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B67.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B68.budget FiniteG3.Row67.B69.budget))))
          (BudgetOn.join (by decide) (by decide)
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B70.budget FiniteG3.Row67.B71.budget)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B72.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B73.budget FiniteG3.Row67.B74.budget)))
            (BudgetOn.join (by decide) (by decide)
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B75.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B76.budget FiniteG3.Row67.B77.budget))
              (BudgetOn.join (by decide) (by decide)
                FiniteG3.Row67.B78.budget
                (BudgetOn.join (by decide) (by decide) FiniteG3.Row67.B79.budget FiniteG3.Row67.B80.budget)))))))
  exact ⟨FiniteG3.Row67.Table.bits, FiniteG3.Row67.Sift.bitsExact,
    FiniteG3.Row67.Sift.countExact, hhead, Tail.All.budget FiniteG3.Row67.Table.bits 67⟩

noncomputable def originalWheelRows : WheelInputs where
  row17 := certifiedRow17
  row19 := certifiedRow19
  row23 := certifiedRow23
  row181 := certifiedRow181
  row29 := certifiedRow29
  row37 := certifiedRow37
  row41 := certifiedRow41
  row43 := certifiedRow43
  row31 := certifiedRow31
  row47 := certifiedRow47
  row53 := certifiedRow53
  row67 := certifiedRow67

theorem strictRepresentationOriginal {n : ℕ}
    (hn : 174173970153 ≤ n) (he : Even n) (hN : n ≤ 2677530181760) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q<r ∧ p+q*r=n) :=
  strictRepresentationLight originalWheelRows hn he hN

#print axioms strictRepresentationOriginal
end Q248Pilot
