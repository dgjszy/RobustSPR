import SPR.N9.WindowCalc.Panel0
import SPR.N9.WindowCalc.Panel1
import SPR.N9.WindowCalc.Panel2
import SPR.N9.WindowCalc.Panel3
import SPR.N9.WindowCalc.Panel4
import SPR.N9.WindowCalc.Panel5

/-!
# Complete binary subdivision of the regular box

The real soundness proof is separate from this finite calculation.
-/

namespace SPR.N9.WindowCalc

/-- Kernel-checked failure of the iterative tests on a cover of the initial box. -/
theorem covered : Blocked start :=
  (Blocked.branch 5
    (Blocked.branch 1
      (Blocked.branch 3
        (Blocked.branch 4
          region0
          (Blocked.branch 5
            (Blocked.branch 1
              region1
              (Blocked.branch 4
                (Blocked.branch 5
                  region2
                  (Blocked.branch 2
                    region3
                    region4))
                (Blocked.branch 2
                  (Blocked.branch 5
                    (Blocked.branch 3
                      region5
                      (Blocked.branch 1
                        region6
                        (Blocked.branch 2
                          region7
                          (Blocked.branch 4
                            region8
                            (Blocked.branch 5
                              region9
                              region10)))))
                    (Blocked.branch 3
                      region11
                      (Blocked.branch 1
                        region12
                        (Blocked.branch 2
                          region13
                          (Blocked.branch 4
                            region14
                            region15)))))
                  (Blocked.branch 3
                    region16
                    (Blocked.branch 5
                      region17
                      (Blocked.branch 1
                        region18
                        (Blocked.branch 2
                          (Blocked.branch 5
                            region19
                            (Blocked.branch 3
                              region20
                              (Blocked.branch 4
                                (Blocked.branch 4
                                  region21
                                  region22)
                                region23)))
                          region24)))))))
            (Blocked.branch 1
              (Blocked.branch 2
                (Blocked.branch 3
                  (Blocked.branch 4
                    region25
                    region26)
                  region27)
                region28)
              (Blocked.branch 5
                (Blocked.branch 2
                  (Blocked.branch 4
                    region29
                    (Blocked.branch 3
                      region30
                      (Blocked.branch 1
                        (Blocked.branch 3
                          (Blocked.branch 4
                            (Blocked.branch 2
                              region31
                              (Blocked.branch 5
                                region32
                                region33))
                            region34)
                          region35)
                        (Blocked.branch 5
                          (Blocked.branch 3
                            region36
                            region37)
                          region38))))
                  (Blocked.branch 3
                    region39
                    (Blocked.branch 4
                      (Blocked.branch 1
                        region40
                        (Blocked.branch 4
                          region41
                          (Blocked.branch 5
                            (Blocked.branch 2
                              (Blocked.branch 3
                                region42
                                (Blocked.branch 5
                                  region43
                                  region44))
                              region45)
                            region46)))
                      (Blocked.branch 1
                        (Blocked.branch 2
                          (Blocked.branch 3
                            (Blocked.branch 5
                              (Blocked.branch 4
                                region47
                                region48)
                              region49)
                            region50)
                          region51)
                        (Blocked.branch 5
                          (Blocked.branch 2
                            (Blocked.branch 3
                              region52
                              (Blocked.branch 4
                                (Blocked.branch 1
                                  region53
                                  region54)
                                region55))
                            region56)
                          region57)))))
                region58))))
        region59)
      (Blocked.branch 3
        (Blocked.branch 4
          region60
          (Blocked.branch 5
            (Blocked.branch 1
              (Blocked.branch 3
                region61
                (Blocked.branch 4
                  region62
                  (Blocked.branch 2
                    (Blocked.branch 5
                      (Blocked.branch 1
                        (Blocked.branch 3
                          region63
                          region64)
                        region65)
                      region66)
                    region67)))
              region68)
            region69))
        (Blocked.branch 4
          region70
          (Blocked.branch 5
            (Blocked.branch 2
              (Blocked.branch 1
                (Blocked.branch 3
                  (Blocked.branch 4
                    (Blocked.branch 5
                      region71
                      region72)
                    (Blocked.branch 5
                      (Blocked.branch 1
                        (Blocked.branch 3
                          (Blocked.branch 2
                            region73
                            (Blocked.branch 5
                              region74
                              (Blocked.branch 4
                                region75
                                (Blocked.branch 1
                                  region76
                                  region77))))
                          region78)
                        (Blocked.branch 2
                          (Blocked.branch 4
                            (Blocked.branch 5
                              region79
                              (Blocked.branch 3
                                region80
                                (Blocked.branch 5
                                  region81
                                  (Blocked.branch 1
                                    region82
                                    (Blocked.branch 2
                                      region83
                                      (Blocked.branch 4
                                        region84
                                        (Blocked.branch 3
                                          region85
                                          region86)))))))
                            region87)
                          (Blocked.branch 4
                            (Blocked.branch 5
                              region88
                              (Blocked.branch 3
                                region89
                                (Blocked.branch 1
                                  region90
                                  region91)))
                            region92)))
                      (Blocked.branch 1
                        region93
                        (Blocked.branch 2
                          region94
                          region95))))
                  region96)
                (Blocked.branch 3
                  region97
                  (Blocked.branch 4
                    (Blocked.branch 5
                      (Blocked.branch 2
                        (Blocked.branch 5
                          region98
                          (Blocked.branch 1
                            region99
                            region100))
                        region101)
                      (Blocked.branch 1
                        region102
                        region103))
                    (Blocked.branch 5
                      (Blocked.branch 2
                        (Blocked.branch 1
                          (Blocked.branch 3
                            (Blocked.branch 5
                              region104
                              (Blocked.branch 4
                                (Blocked.branch 5
                                  region105
                                  region106)
                                region107))
                            region108)
                          region109)
                        region110)
                      region111))))
              region112)
            (Blocked.branch 2
              (Blocked.branch 1
                (Blocked.branch 3
                  (Blocked.branch 5
                    (Blocked.branch 4
                      region113
                      region114)
                    region115)
                  region116)
                region117)
              region118)))))
    region119)

end SPR.N9.WindowCalc
