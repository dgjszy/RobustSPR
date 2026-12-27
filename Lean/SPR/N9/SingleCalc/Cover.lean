import SPR.N9.SingleCalc.Panel0
import SPR.N9.SingleCalc.Panel1
import SPR.N9.SingleCalc.Panel2
import SPR.N9.SingleCalc.Panel3
import SPR.N9.SingleCalc.Panel4
import SPR.N9.SingleCalc.Panel5
import SPR.N9.SingleCalc.Panel6
import SPR.N9.SingleCalc.Panel7

/-!
# Complete binary subdivision of the Single domain

The real soundness proof is separate from this finite calculation.
-/

namespace SPR.N9.SingleCalc

/-- Kernel-checked failure of the iterative tests on a cover of the initial box. -/
theorem covered : Blocked start :=
  (Blocked.branch 3
    (Blocked.branch 3
      (Blocked.branch 1
        (Blocked.branch 2
          region0
          region1)
        (Blocked.branch 2
          (Blocked.branch 4
            (Blocked.branch 5
              (Blocked.branch 7
                (Blocked.branch 6
                  (Blocked.branch 3
                    (Blocked.branch 1
                      region2
                      (Blocked.branch 2
                        (Blocked.branch 4
                          (Blocked.branch 7
                            (Blocked.branch 5
                              (Blocked.branch 6
                                region3
                                (Blocked.branch 3
                                  region4
                                  (Blocked.branch 7
                                    (Blocked.branch 1
                                      region5
                                      (Blocked.branch 2
                                        region6
                                        region7))
                                    region8)))
                              (Blocked.branch 6
                                region9
                                (Blocked.branch 3
                                  region10
                                  (Blocked.branch 2
                                    (Blocked.branch 4
                                      region11
                                      (Blocked.branch 1
                                        region12
                                        (Blocked.branch 5
                                          (Blocked.branch 7
                                            region13
                                            region14)
                                          region15)))
                                    (Blocked.branch 1
                                      region16
                                      (Blocked.branch 5
                                        (Blocked.branch 4
                                          region17
                                          (Blocked.branch 7
                                            region18
                                            region19))
                                        region20))))))
                            (Blocked.branch 5
                              region21
                              (Blocked.branch 6
                                region22
                                (Blocked.branch 3
                                  region23
                                  (Blocked.branch 2
                                    region24
                                    region25)))))
                          (Blocked.branch 7
                            (Blocked.branch 5
                              region26
                              (Blocked.branch 6
                                region27
                                (Blocked.branch 4
                                  (Blocked.branch 3
                                    region28
                                    (Blocked.branch 2
                                      region29
                                      region30))
                                  region31)))
                            region32))
                        (Blocked.branch 7
                          (Blocked.branch 4
                            region33
                            region34)
                          (Blocked.branch 5
                            region35
                            region36))))
                    (Blocked.branch 1
                      (Blocked.branch 4
                        region37
                        region38)
                      (Blocked.branch 2
                        (Blocked.branch 4
                          (Blocked.branch 4
                            region39
                            (Blocked.branch 7
                              (Blocked.branch 5
                                region40
                                region41)
                              region42))
                          (Blocked.branch 7
                            (Blocked.branch 5
                              (Blocked.branch 6
                                region43
                                region44)
                              (Blocked.branch 6
                                region45
                                (Blocked.branch 4
                                  (Blocked.branch 3
                                    (Blocked.branch 2
                                      region46
                                      (Blocked.branch 5
                                        (Blocked.branch 1
                                          region47
                                          region48)
                                        region49))
                                    region50)
                                  region51)))
                            (Blocked.branch 5
                              region52
                              region53)))
                        (Blocked.branch 7
                          (Blocked.branch 4
                            region54
                            (Blocked.branch 5
                              (Blocked.branch 6
                                region55
                                region56)
                              (Blocked.branch 6
                                region57
                                (Blocked.branch 2
                                  (Blocked.branch 3
                                    (Blocked.branch 4
                                      (Blocked.branch 1
                                        region58
                                        region59)
                                      region60)
                                    region61)
                                  region62))))
                          (Blocked.branch 4
                            region63
                            (Blocked.branch 5
                              region64
                              (Blocked.branch 6
                                region65
                                (Blocked.branch 2
                                  (Blocked.branch 3
                                    (Blocked.branch 4
                                      region66
                                      region67)
                                    region68)
                                  (Blocked.branch 1
                                    region69
                                    region70)))))))))
                  (Blocked.branch 3
                    (Blocked.branch 1
                      region71
                      (Blocked.branch 2
                        (Blocked.branch 4
                          (Blocked.branch 7
                            (Blocked.branch 5
                              region72
                              (Blocked.branch 6
                                (Blocked.branch 5
                                  region73
                                  (Blocked.branch 3
                                    region74
                                    region75))
                                region76))
                            region77)
                          (Blocked.branch 7
                            region78
                            region79))
                        region80))
                    region81))
                region82)
              (Blocked.branch 6
                region83
                (Blocked.branch 7
                  (Blocked.branch 3
                    (Blocked.branch 1
                      region84
                      (Blocked.branch 2
                        (Blocked.branch 4
                          (Blocked.branch 5
                            (Blocked.branch 7
                              region85
                              region86)
                            region87)
                          region88)
                        region89))
                    region90)
                  region91)))
            region92)
          (Blocked.branch 4
            (Blocked.branch 5
              (Blocked.branch 7
                (Blocked.branch 6
                  region93
                  region94)
                region95)
              region96)
            (Blocked.branch 5
              region97
              region98))))
      (Blocked.branch 2
        (Blocked.branch 4
          (Blocked.branch 4
            region99
            (Blocked.branch 1
              region100
              (Blocked.branch 5
                (Blocked.branch 6
                  (Blocked.branch 7
                    (Blocked.branch 2
                      region101
                      region102)
                    region103)
                  region104)
                region105)))
          region106)
        (Blocked.branch 1
          (Blocked.branch 4
            region107
            (Blocked.branch 5
              region108
              region109))
          (Blocked.branch 4
            region110
            (Blocked.branch 5
              (Blocked.branch 7
                (Blocked.branch 6
                  (Blocked.branch 1
                    (Blocked.branch 2
                      region111
                      region112)
                    (Blocked.branch 2
                      (Blocked.branch 3
                        (Blocked.branch 4
                          (Blocked.branch 7
                            region113
                            region114)
                          region115)
                        region116)
                      region117))
                  region118)
                region119)
              region120)))))
    (Blocked.branch 4
      region121
      (Blocked.branch 2
        region122
        (Blocked.branch 3
          (Blocked.branch 1
            region123
            region124)
          region125))))

end SPR.N9.SingleCalc
