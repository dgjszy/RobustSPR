import SPR.N9.FreeCalc.Panel0
import SPR.N9.FreeCalc.Panel1
import SPR.N9.FreeCalc.Panel2
import SPR.N9.FreeCalc.Panel3
import SPR.N9.FreeCalc.Panel4

/-!
# Complete binary subdivision of the Free domain

The real soundness proof is separate from this finite calculation.
-/

namespace SPR.N9.FreeCalc

/-- Kernel-checked failure of the iterative tests on a cover of the initial box. -/
theorem covered : Blocked start :=
  (Blocked.branch 1
    (Blocked.branch 1
      (Blocked.branch 1
        (Blocked.branch 2
          (Blocked.branch 3
            (Blocked.branch 4
              region0
              (Blocked.branch 5
                (Blocked.branch 6
                  (Blocked.branch 7
                    (Blocked.branch 1
                      region1
                      region2)
                    region3)
                  region4)
                region5))
            (Blocked.branch 7
              (Blocked.branch 1
                region6
                (Blocked.branch 2
                  region7
                  (Blocked.branch 5
                    (Blocked.branch 3
                      (Blocked.branch 1
                        region8
                        region9)
                      region10)
                    region11)))
              region12))
          (Blocked.branch 4
            region13
            (Blocked.branch 3
              (Blocked.branch 1
                region14
                (Blocked.branch 2
                  (Blocked.branch 3
                    region15
                    region16)
                  region17))
              (Blocked.branch 7
                (Blocked.branch 1
                  region18
                  (Blocked.branch 5
                    (Blocked.branch 6
                      region19
                      (Blocked.branch 1
                        region20
                        region21))
                    region22))
                region23))))
        (Blocked.branch 3
          (Blocked.branch 3
            region24
            (Blocked.branch 2
              (Blocked.branch 2
                region25
                region26)
              region27))
          (Blocked.branch 7
            (Blocked.branch 2
              (Blocked.branch 2
                region28
                region29)
              (Blocked.branch 4
                region30
                (Blocked.branch 5
                  (Blocked.branch 1
                    region31
                    region32)
                  region33)))
            region34)))
      region35)
    region36)

end SPR.N9.FreeCalc
