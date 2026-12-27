import SPR.N8.Atlas566.Check50
import SPR.N8.Atlas566.Check51
import SPR.N8.Atlas566.Check52
import SPR.N8.Atlas566.Check53
import SPR.N8.Atlas566.Check54
import SPR.N8.Atlas566.Check55
import SPR.N8.Atlas566.Check56

/-!
# Reassembling every closed path of the seven-dimensional subdivision
-/

namespace SPR.N8.Atlas566

open Bounds566


/-- At the root we split immediately. Later nodes first contract
once. The midpoint belongs to both closed children. -/
theorem sides (p : List Nat) (j : Nat) (hj : j < 7)
    (l : Checked (route (j :: p)))
    (r : Checked (route ((j + 7) :: p))) : Checked (route p) := by
  have h : ¬ j + 7 < 7 := by omega
  cases p with
  | nil =>
    simp only [route, move, if_pos hj, if_neg h, Nat.add_sub_cancel] at l r
    exact branch 0 j l r
  | cons i p =>
    rw [route, move, if_pos hj] at l
    rw [route, move, if_neg h, Nat.add_sub_cancel] at r
    exact branch 1 j l r

set_option maxRecDepth 5000

-- Reconstruct the complete top of the tree down to the checked tiles.
set_option maxHeartbeats 40000000 in
/-- The unit cube contains no point satisfying the projected inequalities. -/
theorem complete : Checked initial :=
  (sides [] 2 (by decide)
    (sides [2] 4 (by decide)
      (sides [4, 2] 0 (by decide)
        (sides [0, 4, 2] 0 (by decide)
          (sides [0, 0, 4, 2] 2 (by decide)
            (sides [2, 0, 0, 4, 2] 0 (by decide)
              (sides [0, 2, 0, 0, 4, 2] 1 (by decide)
                tile0001
                (sides [8, 0, 2, 0, 0, 4, 2] 6 (by decide)
                  (sides [6, 8, 0, 2, 0, 0, 4, 2] 2 (by decide)
                    (sides [2, 6, 8, 0, 2, 0, 0, 4, 2] 4 (by decide)
                      tile0002
                      (sides [11, 2, 6, 8, 0, 2, 0, 0, 4, 2] 1 (by decide)
                        tile0003
                        tile0004))
                    (sides [9, 6, 8, 0, 2, 0, 0, 4, 2] 3 (by decide)
                      (sides [3, 9, 6, 8, 0, 2, 0, 0, 4, 2] 4 (by decide)
                        tile0005
                        (sides [11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2] 1 (by decide)
                          (sides [1, 11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2] 4 (by decide)
                            tile0006
                            (sides [11, 1, 11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2] 1 (by decide)
                              tile0007
                              tile0008))
                          (sides [8, 11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2] 1 (by decide)
                            (sides [1, 8, 11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2] 4 (by decide)
                              tile0009
                              tile0010)
                            tile0011)))
                      (sides [10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 1 (by decide)
                        (sides [1, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 4 (by decide)
                          tile0012
                          (sides [11, 1, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 1 (by decide)
                            tile0013
                            (sides [8, 11, 1, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 3 (by decide)
                              tile0014
                              tile0015)))
                        (sides [8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 4 (by decide)
                          tile0016
                          (sides [11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 1 (by decide)
                            (sides [1, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 4 (by decide)
                              tile0017
                              (sides [11, 1, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 0 (by decide)
                                tile0018
                                tile0019))
                            (sides [8, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 0 (by decide)
                              tile0020
                              (sides [7, 8, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 4 (by decide)
                                (sides [4, 7, 8, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2] 3 (by decide)
                                  tile0021
                                  tile0022)
                                tile0023)))))))
                  (sides [13, 8, 0, 2, 0, 0, 4, 2] 2 (by decide)
                    tile0024
                    (sides [9, 13, 8, 0, 2, 0, 0, 4, 2] 1 (by decide)
                      tile0025
                      tile0026))))
              (sides [7, 2, 0, 0, 4, 2] 1 (by decide)
                (sides [1, 7, 2, 0, 0, 4, 2] 3 (by decide)
                  (sides [3, 1, 7, 2, 0, 0, 4, 2] 2 (by decide)
                    tile0027
                    tile0028)
                  (sides [10, 1, 7, 2, 0, 0, 4, 2] 1 (by decide)
                    tile0029
                    (sides [8, 10, 1, 7, 2, 0, 0, 4, 2] 3 (by decide)
                      (sides [3, 8, 10, 1, 7, 2, 0, 0, 4, 2] 2 (by decide)
                        tile0030
                        (sides [9, 3, 8, 10, 1, 7, 2, 0, 0, 4, 2] 6 (by decide)
                          tile0031
                          tile0032))
                      tile0033)))
                (sides [8, 7, 2, 0, 0, 4, 2] 2 (by decide)
                  (sides [2, 8, 7, 2, 0, 0, 4, 2] 1 (by decide)
                    tile0034
                    tile0035)
                  (sides [9, 8, 7, 2, 0, 0, 4, 2] 1 (by decide)
                    (sides [1, 9, 8, 7, 2, 0, 0, 4, 2] 3 (by decide)
                      (sides [3, 1, 9, 8, 7, 2, 0, 0, 4, 2] 6 (by decide)
                        (sides [6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                          tile0036
                          (sides [11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2] 5 (by decide)
                            tile0037
                            (sides [12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                              tile0038
                              (sides [11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2] 1 (by decide)
                                (sides [1, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2] 3 (by decide)
                                  tile0039
                                  (sides [10, 1, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2] 3 (by decide)
                                    tile0040
                                    (sides [10, 10, 1, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2] 1 (by decide)
                                      tile0041
                                      tile0042)))
                                (sides [8, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2] 0 (by decide)
                                  (sides [0, 8, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2] 3 (by decide)
                                    tile0043
                                    tile0044)
                                  tile0045)))))
                        tile0046)
                      (sides [10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 1 (by decide)
                        (sides [1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 3 (by decide)
                          (sides [3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 6 (by decide)
                            (sides [6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                              tile0047
                              (sides [11, 6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 5 (by decide)
                                tile0048
                                (sides [12, 11, 6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                                  tile0049
                                  (sides [11, 12, 11, 6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 3 (by decide)
                                    (sides [3, 11, 12, 11, 6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                                      tile0050
                                      tile0051)
                                    tile0052))))
                            tile0053)
                          tile0054)
                        (sides [8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 6 (by decide)
                          (sides [6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 3 (by decide)
                            (sides [3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                              tile0055
                              (sides [11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 5 (by decide)
                                tile0056
                                (sides [12, 11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                                  (sides [4, 12, 11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 0 (by decide)
                                    tile0057
                                    tile0058)
                                  (sides [11, 12, 11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                                    (sides [4, 11, 12, 11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2] 1 (by decide)
                                      tile0059
                                      tile0060)
                                    tile0061))))
                            tile0062)
                          tile0063)))
                    (sides [8, 9, 8, 7, 2, 0, 0, 4, 2] 6 (by decide)
                      (sides [6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 3 (by decide)
                        tile0064
                        (sides [10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                          tile0065
                          (sides [11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 5 (by decide)
                            tile0066
                            (sides [12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                              (sides [4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 1 (by decide)
                                (sides [1, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 3 (by decide)
                                  (sides [3, 1, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 0 (by decide)
                                    (sides [0, 3, 1, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 6 (by decide)
                                      (sides [6, 0, 3, 1, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                                        tile0067
                                        tile0068)
                                      tile0069)
                                    tile0070)
                                  tile0071)
                                (sides [8, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 0 (by decide)
                                  (sides [0, 8, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 3 (by decide)
                                    (sides [3, 0, 8, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 6 (by decide)
                                      tile0072
                                      tile0073)
                                    (sides [10, 0, 8, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 4 (by decide)
                                      tile0074
                                      tile0075))
                                  tile0076))
                              (sides [11, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2] 1 (by decide)
                                tile0077
                                tile0078)))))
                      tile0079)))))
            (sides [9, 0, 0, 4, 2] 1 (by decide)
              (sides [1, 9, 0, 0, 4, 2] 3 (by decide)
                tile0080
                tile0081)
              (sides [8, 9, 0, 0, 4, 2] 0 (by decide)
                (sides [0, 8, 9, 0, 0, 4, 2] 6 (by decide)
                  (sides [6, 0, 8, 9, 0, 0, 4, 2] 2 (by decide)
                    (sides [2, 6, 0, 8, 9, 0, 0, 4, 2] 3 (by decide)
                      (sides [3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                        (sides [1, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                          tile0082
                          (sides [11, 1, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                            tile0083
                            tile0084))
                        (sides [8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 6 (by decide)
                          tile0085
                          (sides [13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                            tile0086
                            (sides [11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 2 (by decide)
                              (sides [2, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                (sides [1, 2, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                  tile0087
                                  (sides [7, 1, 2, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                    tile0088
                                    tile0089))
                                tile0090)
                              (sides [9, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                (sides [1, 9, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  tile0091
                                  tile0092)
                                (sides [8, 9, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                  tile0093
                                  (sides [7, 8, 9, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                    tile0094
                                    tile0095)))))))
                      (sides [10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                        tile0096
                        (sides [8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 6 (by decide)
                          (sides [6, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                            tile0097
                            (sides [11, 6, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                              tile0098
                              tile0099))
                          (sides [13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                            tile0100
                            (sides [11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 0 (by decide)
                              tile0101
                              (sides [7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                (sides [1, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                  tile0102
                                  tile0103)
                                (sides [8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  (sides [4, 8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0104
                                    (sides [12, 4, 8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                      (sides [3, 12, 4, 8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                        (sides [6, 3, 12, 4, 8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          tile0105
                                          tile0106)
                                        tile0107)
                                      tile0108))
                                  tile0109)))))))
                    (sides [9, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                      tile0110
                      (sides [8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 3 (by decide)
                        (sides [3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 6 (by decide)
                          (sides [6, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                            (sides [5, 6, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 2 (by decide)
                              tile0111
                              tile0112)
                            tile0113)
                          (sides [13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                            tile0114
                            (sides [11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                              (sides [5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                (sides [2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                  tile0115
                                  (sides [12, 2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0116
                                    (sides [12, 12, 2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                      tile0117
                                      (sides [8, 12, 12, 2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                        (sides [4, 8, 12, 12, 2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                          tile0118
                                          tile0119)
                                        tile0120))))
                                (sides [9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                  tile0121
                                  (sides [8, 9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                    tile0122
                                    (sides [7, 8, 9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                      tile0123
                                      (sides [12, 7, 8, 9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                        (sides [4, 12, 7, 8, 9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                          tile0124
                                          tile0125)
                                        tile0126)))))
                              (sides [12, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                (sides [4, 12, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                  tile0127
                                  (sides [8, 4, 12, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                    tile0128
                                    tile0129))
                                tile0130))))
                        (sides [10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                          (sides [5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                            tile0131
                            (sides [8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 3 (by decide)
                              (sides [3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                (sides [6, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  tile0132
                                  tile0133)
                                (sides [13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  tile0134
                                  (sides [11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                    tile0135
                                    (sides [7, 11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                      tile0136
                                      (sides [12, 7, 11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                        (sides [4, 12, 7, 11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                          (sides [3, 4, 12, 7, 11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                            tile0137
                                            tile0138)
                                          tile0139)
                                        tile0140)))))
                              tile0141))
                          (sides [12, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                            tile0142
                            tile0143)))))
                  (sides [13, 0, 8, 9, 0, 0, 4, 2] 4 (by decide)
                    tile0144
                    (sides [11, 13, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                      tile0145
                      (sides [8, 11, 13, 0, 8, 9, 0, 0, 4, 2] 0 (by decide)
                        tile0146
                        (sides [7, 8, 11, 13, 0, 8, 9, 0, 0, 4, 2] 2 (by decide)
                          (sides [2, 7, 8, 11, 13, 0, 8, 9, 0, 0, 4, 2] 1 (by decide)
                            tile0147
                            tile0148)
                          (sides [9, 7, 8, 11, 13, 0, 8, 9, 0, 0, 4, 2] 5 (by decide)
                            tile0149
                            tile0150))))))
                (sides [7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                  (sides [1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                    (sides [3, 1, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                      (sides [2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                        tile0151
                        (sides [11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                          (sides [6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                            (sides [1, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                              tile0152
                              (sides [10, 1, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                tile0153
                                (sides [12, 10, 1, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  tile0154
                                  (sides [11, 12, 10, 1, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                    tile0155
                                    tile0156))))
                            (sides [8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                              (sides [4, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                tile0157
                                (sides [12, 4, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                  tile0158
                                  (sides [10, 12, 4, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                    tile0159
                                    tile0160)))
                              (sides [11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                tile0161
                                (sides [10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                  tile0162
                                  (sides [12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                    (sides [4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                      (sides [1, 4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                        tile0163
                                        tile0164)
                                      (sides [8, 4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                        (sides [0, 8, 4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 0, 8, 4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                            tile0165
                                            tile0166)
                                          tile0167)
                                        tile0168))
                                    (sides [11, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                      (sides [5, 11, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                        tile0169
                                        tile0170)
                                      tile0171))))))
                          (sides [13, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                            tile0172
                            (sides [7, 13, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                              tile0173
                              tile0174))))
                      (sides [9, 3, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                        tile0175
                        (sides [11, 9, 3, 1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                          tile0176
                          (sides [10, 11, 9, 3, 1, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                            tile0177
                            (sides [8, 10, 11, 9, 3, 1, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                              tile0178
                              tile0179)))))
                    (sides [10, 1, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                      (sides [1, 10, 1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                        (sides [3, 1, 10, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                          tile0180
                          (sides [11, 3, 1, 10, 1, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                            (sides [2, 11, 3, 1, 10, 1, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                              tile0181
                              (sides [12, 2, 11, 3, 1, 10, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                tile0182
                                tile0183))
                            tile0184))
                        tile0185)
                      (sides [8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                        tile0186
                        (sides [11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                          (sides [2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                            (sides [3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                              (sides [6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                tile0187
                                (sides [12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  (sides [4, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                    tile0188
                                    (sides [8, 4, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                      tile0189
                                      (sides [7, 8, 4, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                        tile0190
                                        tile0191)))
                                  (sides [11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                    (sides [4, 11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                      tile0192
                                      (sides [8, 4, 11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                        (sides [3, 8, 4, 11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 3, 8, 4, 11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                            tile0193
                                            tile0194)
                                          tile0195)
                                        tile0196))
                                    tile0197)))
                              tile0198)
                            tile0199)
                          (sides [9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                            (sides [3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                              (sides [5, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                tile0200
                                tile0201)
                              (sides [12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                (sides [4, 12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                  (sides [6, 4, 12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                    tile0202
                                    (sides [8, 6, 4, 12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                      tile0203
                                      (sides [7, 8, 6, 4, 12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                        tile0204
                                        tile0205)))
                                  tile0206)
                                tile0207))
                            tile0208)))))
                  (sides [8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                    (sides [6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                      (sides [2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                        (sides [3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                          tile0209
                          (sides [11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                            (sides [1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                              (sides [4, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                tile0210
                                (sides [12, 4, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                  tile0211
                                  (sides [10, 12, 4, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                    tile0212
                                    tile0213)))
                              (sides [11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                (sides [0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                  tile0214
                                  (sides [12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                    (sides [4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                      (sides [2, 4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                        tile0215
                                        (sides [10, 2, 4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 10, 2, 4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                            tile0216
                                            tile0217)
                                          tile0218))
                                      (sides [9, 4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                        tile0219
                                        tile0220))
                                    (sides [11, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                      (sides [5, 11, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                        tile0221
                                        tile0222)
                                      tile0223)))
                                tile0224))
                            (sides [8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                              tile0225
                              (sides [12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                (sides [4, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                  tile0226
                                  tile0227)
                                (sides [11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  (sides [4, 11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                    (sides [0, 4, 11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                      tile0228
                                      (sides [9, 0, 4, 11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                        (sides [5, 9, 0, 4, 11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                          tile0229
                                          tile0230)
                                        tile0231))
                                    tile0232)
                                  tile0233)))))
                        (sides [10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                          (sides [4, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                            tile0234
                            (sides [11, 4, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                              tile0235
                              (sides [12, 11, 4, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                tile0236
                                tile0237)))
                          (sides [11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                            (sides [1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                              (sides [0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                tile0238
                                (sides [12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  (sides [4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                    (sides [3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                      (sides [6, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                        tile0239
                                        (sides [11, 6, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          tile0240
                                          tile0241))
                                      (sides [13, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                        (sides [6, 13, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 6, 13, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                            tile0242
                                            tile0243)
                                          tile0244)
                                        tile0245))
                                    tile0246)
                                  (sides [11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                    (sides [4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                      (sides [3, 4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                        (sides [5, 3, 4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                          tile0247
                                          (sides [13, 5, 3, 4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                            (sides [3, 13, 5, 3, 4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                              tile0248
                                              tile0249)
                                            tile0250))
                                        tile0251)
                                      tile0252)
                                    tile0253)))
                              (sides [7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                (sides [4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                  tile0254
                                  (sides [12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                    (sides [3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                      (sides [6, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                        tile0255
                                        tile0256)
                                      (sides [13, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                        (sides [5, 13, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          tile0257
                                          (sides [12, 5, 13, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                            (sides [6, 12, 5, 13, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                              tile0258
                                              tile0259)
                                            tile0260))
                                        tile0261))
                                    tile0262))
                                (sides [11, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                  tile0263
                                  tile0264)))
                            (sides [8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                              (sides [0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                tile0265
                                (sides [12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  (sides [4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                    (sides [3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                      (sides [6, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                        (sides [4, 6, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          tile0266
                                          tile0267)
                                        (sides [11, 6, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                          tile0268
                                          tile0269))
                                      (sides [13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                        (sides [6, 13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 6, 13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                            (sides [3, 5, 6, 13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                              tile0270
                                              tile0271)
                                            (sides [10, 5, 6, 13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                              tile0272
                                              tile0273))
                                          tile0274)
                                        tile0275))
                                    (sides [10, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                      (sides [3, 10, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                        tile0276
                                        tile0277)
                                      tile0278))
                                  (sides [11, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                    (sides [4, 11, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                      (sides [3, 4, 11, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                        (sides [5, 3, 4, 11, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                          tile0279
                                          tile0280)
                                        tile0281)
                                      tile0282)
                                    tile0283)))
                              (sides [7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                tile0284
                                (sides [12, 7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  (sides [4, 12, 7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                    (sides [3, 4, 12, 7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                      (sides [4, 3, 4, 12, 7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                        tile0285
                                        tile0286)
                                      tile0287)
                                    tile0288)
                                  tile0289))))))
                      (sides [9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                        (sides [4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                          tile0290
                          (sides [10, 4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                            tile0291
                            (sides [12, 10, 4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                              tile0292
                              (sides [11, 12, 10, 4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                tile0293
                                (sides [8, 11, 12, 10, 4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                  tile0294
                                  tile0295)))))
                        (sides [11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                          (sides [3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                            (sides [1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                              (sides [4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                tile0296
                                (sides [12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                  (sides [2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                    (sides [0, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                      tile0297
                                      (sides [13, 0, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                        (sides [5, 13, 0, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                          tile0298
                                          (sides [10, 5, 13, 0, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                            tile0299
                                            tile0300))
                                        tile0301))
                                    (sides [7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                      tile0302
                                      (sides [13, 7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                        tile0303
                                        (sides [10, 13, 7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 10, 13, 7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                            tile0304
                                            (sides [11, 5, 10, 13, 7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                              tile0305
                                              tile0306))
                                          tile0307))))
                                  (sides [9, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                    (sides [0, 9, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                      tile0308
                                      tile0309)
                                    (sides [7, 9, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                      tile0310
                                      tile0311))))
                              (sides [11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                tile0312
                                (sides [10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                  tile0313
                                  (sides [12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                    (sides [4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                      (sides [5, 4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                        tile0314
                                        (sides [13, 5, 4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                          (sides [0, 13, 5, 4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                            tile0315
                                            tile0316)
                                          (sides [7, 13, 5, 4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                            tile0317
                                            tile0318)))
                                      tile0319)
                                    tile0320))))
                            (sides [8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                              (sides [0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                (sides [4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                  (sides [2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0321
                                    (sides [12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                      tile0322
                                      (sides [13, 12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                        tile0323
                                        (sides [10, 13, 12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                          (sides [6, 10, 13, 12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                            (sides [5, 6, 10, 13, 12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                              tile0324
                                              tile0325)
                                            tile0326)
                                          tile0327))))
                                  (sides [9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0328
                                    (sides [12, 9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                      tile0329
                                      (sides [13, 12, 9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                        (sides [5, 13, 12, 9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                          (sides [6, 5, 13, 12, 9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                            tile0330
                                            tile0331)
                                          tile0332)
                                        tile0333))))
                                (sides [11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                  (sides [2, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0334
                                    (sides [12, 2, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                      (sides [4, 12, 2, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                        (sides [5, 4, 12, 2, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                          tile0335
                                          tile0336)
                                        tile0337)
                                      tile0338))
                                  (sides [9, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0339
                                    tile0340)))
                              (sides [7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                (sides [4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                  tile0341
                                  (sides [12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                    (sides [2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                      tile0342
                                      (sides [10, 2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                        tile0343
                                        (sides [11, 10, 2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 11, 10, 2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                            tile0344
                                            (sides [12, 5, 11, 10, 2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                              tile0345
                                              tile0346))
                                          tile0347)))
                                    (sides [9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                      tile0348
                                      (sides [11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                        (sides [1, 11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 1, 11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                            tile0349
                                            tile0350)
                                          tile0351)
                                        (sides [8, 11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 8, 11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                            tile0352
                                            tile0353)
                                          tile0354)))))
                                (sides [11, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                  tile0355
                                  (sides [9, 11, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0356
                                    tile0357)))))
                          (sides [10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                            (sides [1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                              (sides [0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                tile0358
                                (sides [12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  (sides [4, 12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                    (sides [3, 4, 12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                      tile0359
                                      (sides [8, 3, 4, 12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                        (sides [2, 8, 3, 4, 12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                          tile0360
                                          tile0361)
                                        tile0362))
                                    tile0363)
                                  tile0364))
                              (sides [7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                (sides [1, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                  (sides [3, 1, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                    tile0365
                                    tile0366)
                                  tile0367)
                                (sides [8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                  (sides [3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                    (sides [4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                      tile0368
                                      (sides [12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                        (sides [4, 12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                          tile0369
                                          tile0370)
                                        (sides [11, 12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                          (sides [3, 11, 12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                            (sides [5, 3, 11, 12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                              tile0371
                                              tile0372)
                                            tile0373)
                                          tile0374)))
                                    tile0375)
                                  tile0376)))
                            (sides [8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                              (sides [3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                                (sides [0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  (sides [4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0377
                                    (sides [12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                      (sides [6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                        (sides [4, 6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 4, 6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                            tile0378
                                            tile0379)
                                          tile0380)
                                        (sides [11, 6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 11, 6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                            tile0381
                                            tile0382)
                                          tile0383))
                                      (sides [13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                        (sides [5, 13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                          (sides [6, 5, 13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                            (sides [3, 6, 5, 13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                              tile0384
                                              (sides [8, 3, 6, 5, 13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                                tile0385
                                                tile0386))
                                            tile0387)
                                          tile0388)
                                        tile0389)))
                                  (sides [11, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0390
                                    tile0391))
                                (sides [7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  (sides [4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0392
                                    (sides [12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                      (sides [4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                        (sides [6, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 6, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                            tile0393
                                            (sides [13, 5, 6, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                              tile0394
                                              tile0395))
                                          tile0396)
                                        (sides [13, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                          (sides [5, 13, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                            (sides [6, 5, 13, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                              tile0397
                                              tile0398)
                                            tile0399)
                                          tile0400))
                                      (sides [11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                        (sides [5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 6 (by decide)
                                          (sides [6, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                            (sides [4, 6, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                              tile0401
                                              tile0402)
                                            tile0403)
                                          (sides [13, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                            (sides [3, 13, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                                              (sides [1, 3, 13, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                                tile0404
                                                tile0405)
                                              (sides [8, 3, 13, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                                                tile0406
                                                tile0407))
                                            tile0408))
                                        tile0409)))
                                  (sides [11, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                                    tile0410
                                    (sides [12, 11, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                      tile0411
                                      tile0412))))
                              tile0413)))))
                    (sides [13, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                      tile0414
                      (sides [11, 13, 8, 7, 8, 9, 0, 0, 4, 2] 0 (by decide)
                        (sides [0, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                          tile0415
                          tile0416)
                        (sides [7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2] 2 (by decide)
                          (sides [2, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                            (sides [1, 2, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                              tile0417
                              tile0418)
                            tile0419)
                          (sides [9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2] 1 (by decide)
                            (sides [1, 9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                              tile0420
                              tile0421)
                            (sides [8, 9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2] 5 (by decide)
                              tile0422
                              (sides [12, 8, 9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2] 3 (by decide)
                                (sides [3, 12, 8, 9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2] 4 (by decide)
                                  tile0423
                                  tile0424)
                                tile0425)))))))))))
          (sides [7, 0, 4, 2] 1 (by decide)
            (sides [1, 7, 0, 4, 2] 3 (by decide)
              (sides [3, 1, 7, 0, 4, 2] 2 (by decide)
                (sides [2, 3, 1, 7, 0, 4, 2] 2 (by decide)
                  tile0426
                  (sides [9, 2, 3, 1, 7, 0, 4, 2] 1 (by decide)
                    tile0427
                    (sides [8, 9, 2, 3, 1, 7, 0, 4, 2] 6 (by decide)
                      tile0428
                      tile0429)))
                tile0430)
              (sides [10, 1, 7, 0, 4, 2] 1 (by decide)
                (sides [1, 10, 1, 7, 0, 4, 2] 3 (by decide)
                  (sides [3, 1, 10, 1, 7, 0, 4, 2] 2 (by decide)
                    tile0431
                    tile0432)
                  tile0433)
                (sides [8, 10, 1, 7, 0, 4, 2] 3 (by decide)
                  (sides [3, 8, 10, 1, 7, 0, 4, 2] 2 (by decide)
                    (sides [2, 3, 8, 10, 1, 7, 0, 4, 2] 2 (by decide)
                      tile0434
                      (sides [9, 2, 3, 8, 10, 1, 7, 0, 4, 2] 1 (by decide)
                        (sides [1, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2] 6 (by decide)
                          (sides [6, 1, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2] 3 (by decide)
                            tile0435
                            tile0436)
                          tile0437)
                        (sides [8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2] 6 (by decide)
                          (sides [6, 8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2] 4 (by decide)
                            tile0438
                            (sides [11, 6, 8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2] 3 (by decide)
                              (sides [3, 11, 6, 8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2] 5 (by decide)
                                tile0439
                                (sides [12, 3, 11, 6, 8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2] 0 (by decide)
                                  tile0440
                                  tile0441))
                              tile0442))
                          tile0443)))
                    (sides [9, 3, 8, 10, 1, 7, 0, 4, 2] 1 (by decide)
                      tile0444
                      (sides [8, 9, 3, 8, 10, 1, 7, 0, 4, 2] 6 (by decide)
                        (sides [6, 8, 9, 3, 8, 10, 1, 7, 0, 4, 2] 4 (by decide)
                          tile0445
                          (sides [11, 6, 8, 9, 3, 8, 10, 1, 7, 0, 4, 2] 3 (by decide)
                            tile0446
                            (sides [10, 11, 6, 8, 9, 3, 8, 10, 1, 7, 0, 4, 2] 2 (by decide)
                              (sides [2, 10, 11, 6, 8, 9, 3, 8, 10, 1, 7, 0, 4, 2] 0 (by decide)
                                tile0447
                                tile0448)
                              tile0449)))
                        tile0450)))
                  (sides [10, 8, 10, 1, 7, 0, 4, 2] 2 (by decide)
                    tile0451
                    (sides [9, 10, 8, 10, 1, 7, 0, 4, 2] 1 (by decide)
                      tile0452
                      tile0453)))))
            (sides [8, 7, 0, 4, 2] 2 (by decide)
              (sides [2, 8, 7, 0, 4, 2] 1 (by decide)
                (sides [1, 2, 8, 7, 0, 4, 2] 3 (by decide)
                  (sides [3, 1, 2, 8, 7, 0, 4, 2] 2 (by decide)
                    tile0454
                    tile0455)
                  (sides [10, 1, 2, 8, 7, 0, 4, 2] 0 (by decide)
                    (sides [0, 10, 1, 2, 8, 7, 0, 4, 2] 2 (by decide)
                      tile0456
                      (sides [9, 0, 10, 1, 2, 8, 7, 0, 4, 2] 1 (by decide)
                        (sides [1, 9, 0, 10, 1, 2, 8, 7, 0, 4, 2] 3 (by decide)
                          tile0457
                          tile0458)
                        tile0459))
                    (sides [7, 10, 1, 2, 8, 7, 0, 4, 2] 2 (by decide)
                      tile0460
                      (sides [9, 7, 10, 1, 2, 8, 7, 0, 4, 2] 1 (by decide)
                        tile0461
                        tile0462))))
                tile0463)
              (sides [9, 8, 7, 0, 4, 2] 1 (by decide)
                (sides [1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                  (sides [3, 1, 9, 8, 7, 0, 4, 2] 2 (by decide)
                    (sides [2, 3, 1, 9, 8, 7, 0, 4, 2] 0 (by decide)
                      (sides [0, 2, 3, 1, 9, 8, 7, 0, 4, 2] 6 (by decide)
                        (sides [6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                          tile0464
                          (sides [11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                            (sides [1, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                              tile0465
                              (sides [10, 1, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                tile0466
                                (sides [11, 10, 1, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2] 5 (by decide)
                                  tile0467
                                  tile0468)))
                            (sides [8, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                              tile0469
                              (sides [11, 8, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2] 2 (by decide)
                                tile0470
                                tile0471))))
                        tile0472)
                      (sides [7, 2, 3, 1, 9, 8, 7, 0, 4, 2] 6 (by decide)
                        (sides [6, 7, 2, 3, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                          tile0473
                          (sides [11, 6, 7, 2, 3, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                            tile0474
                            (sides [8, 11, 6, 7, 2, 3, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                              tile0475
                              tile0476)))
                        tile0477))
                    (sides [9, 3, 1, 9, 8, 7, 0, 4, 2] 0 (by decide)
                      (sides [0, 9, 3, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                        tile0478
                        (sides [11, 0, 9, 3, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                          tile0479
                          (sides [8, 11, 0, 9, 3, 1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                            tile0480
                            (sides [10, 8, 11, 0, 9, 3, 1, 9, 8, 7, 0, 4, 2] 6 (by decide)
                              (sides [6, 10, 8, 11, 0, 9, 3, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                tile0481
                                tile0482)
                              tile0483))))
                      (sides [7, 9, 3, 1, 9, 8, 7, 0, 4, 2] 6 (by decide)
                        (sides [6, 7, 9, 3, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                          tile0484
                          tile0485)
                        tile0486)))
                  (sides [10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                    (sides [1, 10, 1, 9, 8, 7, 0, 4, 2] 0 (by decide)
                      (sides [0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                        (sides [3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 6 (by decide)
                          (sides [6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                            tile0487
                            (sides [11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 2 (by decide)
                              (sides [2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                (sides [4, 2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 5 (by decide)
                                  tile0488
                                  (sides [12, 4, 2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                    tile0489
                                    tile0490))
                                (sides [11, 2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 5 (by decide)
                                  tile0491
                                  (sides [12, 11, 2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                    tile0492
                                    tile0493)))
                              (sides [9, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                (sides [4, 9, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 5 (by decide)
                                  tile0494
                                  (sides [12, 4, 9, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                    tile0495
                                    tile0496))
                                tile0497)))
                          tile0498)
                        tile0499)
                      (sides [7, 1, 10, 1, 9, 8, 7, 0, 4, 2] 6 (by decide)
                        (sides [6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                          (sides [3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                            tile0500
                            (sides [11, 3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2] 2 (by decide)
                              tile0501
                              (sides [9, 11, 3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                (sides [4, 9, 11, 3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2] 5 (by decide)
                                  tile0502
                                  (sides [12, 4, 9, 11, 3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                    tile0503
                                    tile0504))
                                tile0505)))
                          tile0506)
                        tile0507))
                    (sides [8, 10, 1, 9, 8, 7, 0, 4, 2] 0 (by decide)
                      (sides [0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 6 (by decide)
                        (sides [6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                          tile0508
                          (sides [11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 2 (by decide)
                            (sides [2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                              (sides [3, 2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                (sides [4, 3, 2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 5 (by decide)
                                  tile0509
                                  (sides [12, 4, 3, 2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                    (sides [1, 12, 4, 3, 2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                                      tile0510
                                      tile0511)
                                    tile0512))
                                tile0513)
                              tile0514)
                            (sides [9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                              (sides [3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                (sides [4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 5 (by decide)
                                  tile0515
                                  (sides [12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                    (sides [1, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                                      (sides [3, 1, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 6 (by decide)
                                        tile0516
                                        tile0517)
                                      (sides [10, 1, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                        tile0518
                                        tile0519))
                                    (sides [8, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 6 (by decide)
                                      (sides [6, 8, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                        tile0520
                                        tile0521)
                                      (sides [13, 8, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 0 (by decide)
                                        tile0522
                                        tile0523))))
                                (sides [11, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                  tile0524
                                  (sides [8, 11, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 5 (by decide)
                                    tile0525
                                    tile0526)))
                              tile0527)))
                        (sides [13, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                          tile0528
                          (sides [11, 13, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 2 (by decide)
                            tile0529
                            (sides [9, 11, 13, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2] 5 (by decide)
                              tile0530
                              tile0531))))
                      (sides [7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 6 (by decide)
                        (sides [6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                          tile0532
                          (sides [11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 2 (by decide)
                            (sides [2, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                              tile0533
                              tile0534)
                            (sides [9, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                              (sides [3, 9, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                (sides [4, 3, 9, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                  tile0535
                                  tile0536)
                                (sides [11, 3, 9, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                  tile0537
                                  tile0538))
                              tile0539)))
                        (sides [13, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 4 (by decide)
                          tile0540
                          (sides [11, 13, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 2 (by decide)
                            tile0541
                            (sides [9, 11, 13, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2] 3 (by decide)
                              tile0542
                              tile0543)))))))
                (sides [8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                  (sides [0, 8, 9, 8, 7, 0, 4, 2] 6 (by decide)
                    (sides [6, 0, 8, 9, 8, 7, 0, 4, 2] 2 (by decide)
                      (sides [2, 6, 0, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                        tile0544
                        (sides [10, 2, 6, 0, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                          tile0545
                          (sides [11, 10, 2, 6, 0, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                            (sides [1, 11, 10, 2, 6, 0, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                              tile0546
                              tile0547)
                            tile0548)))
                      (sides [9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                        (sides [4, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                          tile0549
                          (sides [10, 4, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                            tile0550
                            tile0551))
                        (sides [11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                          (sides [1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                            (sides [4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 5 (by decide)
                              tile0552
                              (sides [12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                                (sides [3, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 2 (by decide)
                                  tile0553
                                  (sides [9, 3, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 6 (by decide)
                                    tile0554
                                    tile0555))
                                (sides [10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                                  (sides [0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                    (sides [1, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                                      (sides [3, 1, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 2 (by decide)
                                        tile0556
                                        (sides [9, 3, 1, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 6 (by decide)
                                          tile0557
                                          tile0558))
                                      tile0559)
                                    (sides [8, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                                      (sides [3, 8, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 6 (by decide)
                                        tile0560
                                        tile0561)
                                      tile0562))
                                  tile0563)))
                            (sides [11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                              (sides [3, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 2 (by decide)
                                (sides [2, 3, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                                  tile0564
                                  tile0565)
                                (sides [9, 3, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                                  tile0566
                                  tile0567))
                              (sides [10, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                                (sides [0, 10, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                  tile0568
                                  tile0569)
                                (sides [7, 10, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                  tile0570
                                  tile0571))))
                          (sides [8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                            (sides [4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 5 (by decide)
                              tile0572
                              (sides [12, 4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                                tile0573
                                (sides [10, 12, 4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                                  (sides [0, 10, 12, 4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                                    (sides [3, 0, 10, 12, 4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 6 (by decide)
                                      tile0574
                                      tile0575)
                                    tile0576)
                                  tile0577)))
                            (sides [11, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                              (sides [0, 11, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                                tile0578
                                tile0579)
                              (sides [7, 11, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                                tile0580
                                tile0581))))))
                    (sides [13, 0, 8, 9, 8, 7, 0, 4, 2] 2 (by decide)
                      tile0582
                      (sides [9, 13, 0, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                        tile0583
                        (sides [11, 9, 13, 0, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                          (sides [1, 11, 9, 13, 0, 8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                            tile0584
                            (sides [7, 1, 11, 9, 13, 0, 8, 9, 8, 7, 0, 4, 2] 5 (by decide)
                              tile0585
                              tile0586))
                          (sides [8, 11, 9, 13, 0, 8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                            tile0587
                            tile0588)))))
                  (sides [7, 8, 9, 8, 7, 0, 4, 2] 6 (by decide)
                    (sides [6, 7, 8, 9, 8, 7, 0, 4, 2] 2 (by decide)
                      (sides [2, 6, 7, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                        (sides [1, 2, 6, 7, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                          tile0589
                          tile0590)
                        tile0591)
                      (sides [9, 6, 7, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                        tile0592
                        (sides [11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                          (sides [1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                            (sides [4, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                              tile0593
                              tile0594)
                            (sides [11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2] 3 (by decide)
                              (sides [3, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2] 2 (by decide)
                                tile0595
                                (sides [9, 3, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                                  tile0596
                                  tile0597))
                              (sides [10, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                                (sides [0, 10, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                  tile0598
                                  tile0599)
                                (sides [7, 10, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                                  tile0600
                                  tile0601))))
                          tile0602)))
                    (sides [13, 7, 8, 9, 8, 7, 0, 4, 2] 2 (by decide)
                      tile0603
                      (sides [9, 13, 7, 8, 9, 8, 7, 0, 4, 2] 4 (by decide)
                        tile0604
                        (sides [11, 9, 13, 7, 8, 9, 8, 7, 0, 4, 2] 1 (by decide)
                          (sides [1, 11, 9, 13, 7, 8, 9, 8, 7, 0, 4, 2] 5 (by decide)
                            (sides [5, 1, 11, 9, 13, 7, 8, 9, 8, 7, 0, 4, 2] 0 (by decide)
                              tile0605
                              tile0606)
                            tile0607)
                          tile0608)))))))))
        (sides [7, 4, 2] 1 (by decide)
          (sides [1, 7, 4, 2] 3 (by decide)
            (sides [3, 1, 7, 4, 2] 3 (by decide)
              (sides [3, 3, 1, 7, 4, 2] 3 (by decide)
                tile0609
                (sides [10, 3, 3, 1, 7, 4, 2] 1 (by decide)
                  (sides [1, 10, 3, 3, 1, 7, 4, 2] 6 (by decide)
                    (sides [6, 1, 10, 3, 3, 1, 7, 4, 2] 4 (by decide)
                      tile0610
                      tile0611)
                    tile0612)
                  (sides [8, 10, 3, 3, 1, 7, 4, 2] 0 (by decide)
                    tile0613
                    tile0614)))
              (sides [10, 3, 1, 7, 4, 2] 4 (by decide)
                (sides [4, 10, 3, 1, 7, 4, 2] 6 (by decide)
                  (sides [6, 4, 10, 3, 1, 7, 4, 2] 1 (by decide)
                    (sides [1, 6, 4, 10, 3, 1, 7, 4, 2] 3 (by decide)
                      tile0615
                      tile0616)
                    (sides [8, 6, 4, 10, 3, 1, 7, 4, 2] 0 (by decide)
                      tile0617
                      (sides [7, 8, 6, 4, 10, 3, 1, 7, 4, 2] 2 (by decide)
                        (sides [2, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2] 1 (by decide)
                          (sides [1, 2, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2] 2 (by decide)
                            tile0618
                            tile0619)
                          (sides [8, 2, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2] 6 (by decide)
                            (sides [6, 8, 2, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2] 2 (by decide)
                              tile0620
                              tile0621)
                            tile0622))
                        (sides [9, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2] 2 (by decide)
                          (sides [2, 9, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2] 1 (by decide)
                            tile0623
                            (sides [8, 2, 9, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2] 6 (by decide)
                              tile0624
                              tile0625))
                          tile0626))))
                  tile0627)
                (sides [11, 10, 3, 1, 7, 4, 2] 1 (by decide)
                  (sides [1, 11, 10, 3, 1, 7, 4, 2] 3 (by decide)
                    (sides [3, 1, 11, 10, 3, 1, 7, 4, 2] 6 (by decide)
                      (sides [6, 3, 1, 11, 10, 3, 1, 7, 4, 2] 2 (by decide)
                        (sides [2, 6, 3, 1, 11, 10, 3, 1, 7, 4, 2] 1 (by decide)
                          tile0628
                          (sides [8, 2, 6, 3, 1, 11, 10, 3, 1, 7, 4, 2] 0 (by decide)
                            tile0629
                            tile0630))
                        tile0631)
                      (sides [13, 3, 1, 11, 10, 3, 1, 7, 4, 2] 0 (by decide)
                        tile0632
                        tile0633))
                    (sides [10, 1, 11, 10, 3, 1, 7, 4, 2] 6 (by decide)
                      (sides [6, 10, 1, 11, 10, 3, 1, 7, 4, 2] 2 (by decide)
                        tile0634
                        tile0635)
                      tile0636))
                  (sides [8, 11, 10, 3, 1, 7, 4, 2] 6 (by decide)
                    (sides [6, 8, 11, 10, 3, 1, 7, 4, 2] 4 (by decide)
                      (sides [4, 6, 8, 11, 10, 3, 1, 7, 4, 2] 0 (by decide)
                        (sides [0, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2] 3 (by decide)
                          tile0637
                          tile0638)
                        (sides [7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2] 6 (by decide)
                          (sides [6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2] 3 (by decide)
                            (sides [3, 6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2] 2 (by decide)
                              tile0639
                              tile0640)
                            (sides [10, 6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2] 1 (by decide)
                              tile0641
                              (sides [8, 10, 6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2] 2 (by decide)
                                tile0642
                                (sides [9, 8, 10, 6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2] 3 (by decide)
                                  tile0643
                                  tile0644))))
                          (sides [13, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2] 5 (by decide)
                            (sides [5, 13, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2] 2 (by decide)
                              tile0645
                              tile0646)
                            tile0647)))
                      (sides [11, 6, 8, 11, 10, 3, 1, 7, 4, 2] 6 (by decide)
                        (sides [6, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2] 1 (by decide)
                          tile0648
                          tile0649)
                        (sides [13, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2] 0 (by decide)
                          (sides [0, 13, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2] 3 (by decide)
                            tile0650
                            tile0651)
                          (sides [7, 13, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2] 1 (by decide)
                            tile0652
                            (sides [8, 7, 13, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2] 2 (by decide)
                              tile0653
                              tile0654)))))
                    (sides [13, 8, 11, 10, 3, 1, 7, 4, 2] 0 (by decide)
                      tile0655
                      (sides [7, 13, 8, 11, 10, 3, 1, 7, 4, 2] 3 (by decide)
                        (sides [3, 7, 13, 8, 11, 10, 3, 1, 7, 4, 2] 5 (by decide)
                          tile0656
                          tile0657)
                        (sides [10, 7, 13, 8, 11, 10, 3, 1, 7, 4, 2] 2 (by decide)
                          tile0658
                          tile0659)))))))
            (sides [10, 1, 7, 4, 2] 1 (by decide)
              (sides [1, 10, 1, 7, 4, 2] 3 (by decide)
                (sides [3, 1, 10, 1, 7, 4, 2] 2 (by decide)
                  (sides [2, 3, 1, 10, 1, 7, 4, 2] 3 (by decide)
                    (sides [3, 2, 3, 1, 10, 1, 7, 4, 2] 1 (by decide)
                      tile0660
                      (sides [8, 3, 2, 3, 1, 10, 1, 7, 4, 2] 2 (by decide)
                        tile0661
                        tile0662))
                    (sides [10, 2, 3, 1, 10, 1, 7, 4, 2] 1 (by decide)
                      tile0663
                      tile0664))
                  (sides [9, 3, 1, 10, 1, 7, 4, 2] 3 (by decide)
                    tile0665
                    tile0666))
                tile0667)
              (sides [8, 10, 1, 7, 4, 2] 3 (by decide)
                (sides [3, 8, 10, 1, 7, 4, 2] 2 (by decide)
                  (sides [2, 3, 8, 10, 1, 7, 4, 2] 1 (by decide)
                    (sides [1, 2, 3, 8, 10, 1, 7, 4, 2] 0 (by decide)
                      (sides [0, 1, 2, 3, 8, 10, 1, 7, 4, 2] 2 (by decide)
                        tile0668
                        tile0669)
                      tile0670)
                    (sides [8, 2, 3, 8, 10, 1, 7, 4, 2] 0 (by decide)
                      (sides [0, 8, 2, 3, 8, 10, 1, 7, 4, 2] 2 (by decide)
                        tile0671
                        tile0672)
                      (sides [7, 8, 2, 3, 8, 10, 1, 7, 4, 2] 6 (by decide)
                        (sides [6, 7, 8, 2, 3, 8, 10, 1, 7, 4, 2] 2 (by decide)
                          tile0673
                          tile0674)
                        tile0675)))
                  (sides [9, 3, 8, 10, 1, 7, 4, 2] 0 (by decide)
                    (sides [0, 9, 3, 8, 10, 1, 7, 4, 2] 1 (by decide)
                      (sides [1, 0, 9, 3, 8, 10, 1, 7, 4, 2] 6 (by decide)
                        (sides [6, 1, 0, 9, 3, 8, 10, 1, 7, 4, 2] 3 (by decide)
                          tile0676
                          tile0677)
                        tile0678)
                      (sides [8, 0, 9, 3, 8, 10, 1, 7, 4, 2] 6 (by decide)
                        (sides [6, 8, 0, 9, 3, 8, 10, 1, 7, 4, 2] 4 (by decide)
                          tile0679
                          (sides [11, 6, 8, 0, 9, 3, 8, 10, 1, 7, 4, 2] 3 (by decide)
                            tile0680
                            (sides [10, 11, 6, 8, 0, 9, 3, 8, 10, 1, 7, 4, 2] 2 (by decide)
                              tile0681
                              tile0682)))
                        tile0683))
                    (sides [7, 9, 3, 8, 10, 1, 7, 4, 2] 1 (by decide)
                      (sides [1, 7, 9, 3, 8, 10, 1, 7, 4, 2] 6 (by decide)
                        (sides [6, 1, 7, 9, 3, 8, 10, 1, 7, 4, 2] 3 (by decide)
                          tile0684
                          tile0685)
                        tile0686)
                      (sides [8, 7, 9, 3, 8, 10, 1, 7, 4, 2] 6 (by decide)
                        (sides [6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2] 4 (by decide)
                          tile0687
                          (sides [11, 6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2] 4 (by decide)
                            (sides [4, 11, 6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2] 3 (by decide)
                              (sides [3, 4, 11, 6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2] 6 (by decide)
                                tile0688
                                tile0689)
                              tile0690)
                            (sides [11, 11, 6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2] 3 (by decide)
                              tile0691
                              tile0692)))
                        (sides [13, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2] 4 (by decide)
                          tile0693
                          tile0694)))))
                (sides [10, 8, 10, 1, 7, 4, 2] 1 (by decide)
                  (sides [1, 10, 8, 10, 1, 7, 4, 2] 2 (by decide)
                    tile0695
                    tile0696)
                  (sides [8, 10, 8, 10, 1, 7, 4, 2] 0 (by decide)
                    (sides [0, 8, 10, 8, 10, 1, 7, 4, 2] 2 (by decide)
                      tile0697
                      (sides [9, 0, 8, 10, 8, 10, 1, 7, 4, 2] 6 (by decide)
                        tile0698
                        tile0699))
                    (sides [7, 8, 10, 8, 10, 1, 7, 4, 2] 2 (by decide)
                      tile0700
                      tile0701))))))
          (sides [8, 7, 4, 2] 0 (by decide)
            (sides [0, 8, 7, 4, 2] 2 (by decide)
              (sides [2, 0, 8, 7, 4, 2] 1 (by decide)
                (sides [1, 2, 0, 8, 7, 4, 2] 3 (by decide)
                  (sides [3, 1, 2, 0, 8, 7, 4, 2] 2 (by decide)
                    tile0702
                    (sides [9, 3, 1, 2, 0, 8, 7, 4, 2] 6 (by decide)
                      (sides [6, 9, 3, 1, 2, 0, 8, 7, 4, 2] 0 (by decide)
                        tile0703
                        tile0704)
                      tile0705))
                  (sides [10, 1, 2, 0, 8, 7, 4, 2] 6 (by decide)
                    (sides [6, 10, 1, 2, 0, 8, 7, 4, 2] 1 (by decide)
                      (sides [1, 6, 10, 1, 2, 0, 8, 7, 4, 2] 3 (by decide)
                        (sides [3, 1, 6, 10, 1, 2, 0, 8, 7, 4, 2] 2 (by decide)
                          tile0706
                          (sides [9, 3, 1, 6, 10, 1, 2, 0, 8, 7, 4, 2] 0 (by decide)
                            tile0707
                            tile0708))
                        tile0709)
                      tile0710)
                    tile0711))
                tile0712)
              (sides [9, 0, 8, 7, 4, 2] 1 (by decide)
                (sides [1, 9, 0, 8, 7, 4, 2] 6 (by decide)
                  (sides [6, 1, 9, 0, 8, 7, 4, 2] 4 (by decide)
                    (sides [4, 6, 1, 9, 0, 8, 7, 4, 2] 2 (by decide)
                      (sides [2, 4, 6, 1, 9, 0, 8, 7, 4, 2] 1 (by decide)
                        tile0713
                        tile0714)
                      (sides [9, 4, 6, 1, 9, 0, 8, 7, 4, 2] 1 (by decide)
                        tile0715
                        (sides [8, 9, 4, 6, 1, 9, 0, 8, 7, 4, 2] 0 (by decide)
                          tile0716
                          tile0717)))
                    (sides [11, 6, 1, 9, 0, 8, 7, 4, 2] 4 (by decide)
                      (sides [4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 2 (by decide)
                        (sides [2, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 1 (by decide)
                          (sides [1, 2, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 3 (by decide)
                            (sides [3, 1, 2, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 0 (by decide)
                              tile0718
                              tile0719)
                            tile0720)
                          (sides [8, 2, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 0 (by decide)
                            tile0721
                            tile0722))
                        (sides [9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 1 (by decide)
                          (sides [1, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 3 (by decide)
                            tile0723
                            (sides [10, 1, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 0 (by decide)
                              tile0724
                              tile0725))
                          (sides [8, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 0 (by decide)
                            (sides [0, 8, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 3 (by decide)
                              tile0726
                              tile0727)
                            (sides [7, 8, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 5 (by decide)
                              (sides [5, 7, 8, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2] 6 (by decide)
                                tile0728
                                tile0729)
                              tile0730))))
                      (sides [11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 1 (by decide)
                        (sides [1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 3 (by decide)
                          (sides [3, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 3 (by decide)
                            tile0731
                            (sides [10, 3, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 6 (by decide)
                              tile0732
                              (sides [13, 10, 3, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 3 (by decide)
                                tile0733
                                tile0734)))
                          (sides [10, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 0 (by decide)
                            (sides [0, 10, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 2 (by decide)
                              tile0735
                              tile0736)
                            tile0737))
                        (sides [8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 0 (by decide)
                          (sides [0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 2 (by decide)
                            (sides [2, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 3 (by decide)
                              tile0738
                              (sides [10, 2, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 1 (by decide)
                                tile0739
                                tile0740))
                            (sides [9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 4 (by decide)
                              (sides [4, 9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 6 (by decide)
                                tile0741
                                (sides [13, 4, 9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 5 (by decide)
                                  (sides [5, 13, 4, 9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 5 (by decide)
                                    tile0742
                                    tile0743)
                                  tile0744))
                              (sides [11, 9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 6 (by decide)
                                tile0745
                                tile0746)))
                          (sides [7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 2 (by decide)
                            (sides [2, 7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 1 (by decide)
                              tile0747
                              tile0748)
                            (sides [9, 7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 4 (by decide)
                              (sides [4, 9, 7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 5 (by decide)
                                (sides [5, 4, 9, 7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2] 6 (by decide)
                                  tile0749
                                  tile0750)
                                tile0751)
                              tile0752))))))
                  (sides [13, 1, 9, 0, 8, 7, 4, 2] 0 (by decide)
                    (sides [0, 13, 1, 9, 0, 8, 7, 4, 2] 4 (by decide)
                      tile0753
                      (sides [11, 0, 13, 1, 9, 0, 8, 7, 4, 2] 4 (by decide)
                        tile0754
                        (sides [11, 11, 0, 13, 1, 9, 0, 8, 7, 4, 2] 1 (by decide)
                          tile0755
                          (sides [8, 11, 11, 0, 13, 1, 9, 0, 8, 7, 4, 2] 2 (by decide)
                            tile0756
                            tile0757))))
                    (sides [7, 13, 1, 9, 0, 8, 7, 4, 2] 1 (by decide)
                      (sides [1, 7, 13, 1, 9, 0, 8, 7, 4, 2] 3 (by decide)
                        tile0758
                        tile0759)
                      (sides [8, 7, 13, 1, 9, 0, 8, 7, 4, 2] 2 (by decide)
                        tile0760
                        (sides [9, 8, 7, 13, 1, 9, 0, 8, 7, 4, 2] 4 (by decide)
                          tile0761
                          (sides [11, 9, 8, 7, 13, 1, 9, 0, 8, 7, 4, 2] 4 (by decide)
                            tile0762
                            tile0763))))))
                (sides [8, 9, 0, 8, 7, 4, 2] 0 (by decide)
                  (sides [0, 8, 9, 0, 8, 7, 4, 2] 6 (by decide)
                    (sides [6, 0, 8, 9, 0, 8, 7, 4, 2] 1 (by decide)
                      (sides [1, 6, 0, 8, 9, 0, 8, 7, 4, 2] 2 (by decide)
                        tile0764
                        (sides [9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2] 4 (by decide)
                          tile0765
                          (sides [11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2] 4 (by decide)
                            tile0766
                            (sides [11, 11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2] 4 (by decide)
                              (sides [4, 11, 11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2] 5 (by decide)
                                (sides [5, 4, 11, 11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2] 6 (by decide)
                                  tile0767
                                  tile0768)
                                tile0769)
                              (sides [11, 11, 11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2] 6 (by decide)
                                tile0770
                                tile0771)))))
                      tile0772)
                    tile0773)
                  (sides [7, 8, 9, 0, 8, 7, 4, 2] 6 (by decide)
                    (sides [6, 7, 8, 9, 0, 8, 7, 4, 2] 1 (by decide)
                      (sides [1, 6, 7, 8, 9, 0, 8, 7, 4, 2] 2 (by decide)
                        tile0774
                        (sides [9, 1, 6, 7, 8, 9, 0, 8, 7, 4, 2] 4 (by decide)
                          tile0775
                          (sides [11, 9, 1, 6, 7, 8, 9, 0, 8, 7, 4, 2] 4 (by decide)
                            tile0776
                            tile0777)))
                      tile0778)
                    tile0779))))
            (sides [7, 8, 7, 4, 2] 1 (by decide)
              (sides [1, 7, 8, 7, 4, 2] 2 (by decide)
                (sides [2, 1, 7, 8, 7, 4, 2] 6 (by decide)
                  (sides [6, 2, 1, 7, 8, 7, 4, 2] 1 (by decide)
                    (sides [1, 6, 2, 1, 7, 8, 7, 4, 2] 2 (by decide)
                      tile0780
                      (sides [9, 1, 6, 2, 1, 7, 8, 7, 4, 2] 3 (by decide)
                        (sides [3, 9, 1, 6, 2, 1, 7, 8, 7, 4, 2] 4 (by decide)
                          tile0781
                          tile0782)
                        (sides [10, 9, 1, 6, 2, 1, 7, 8, 7, 4, 2] 0 (by decide)
                          (sides [0, 10, 9, 1, 6, 2, 1, 7, 8, 7, 4, 2] 3 (by decide)
                            tile0783
                            tile0784)
                          (sides [7, 10, 9, 1, 6, 2, 1, 7, 8, 7, 4, 2] 4 (by decide)
                            tile0785
                            tile0786))))
                    tile0787)
                  tile0788)
                (sides [9, 1, 7, 8, 7, 4, 2] 1 (by decide)
                  (sides [1, 9, 1, 7, 8, 7, 4, 2] 6 (by decide)
                    (sides [6, 1, 9, 1, 7, 8, 7, 4, 2] 4 (by decide)
                      (sides [4, 6, 1, 9, 1, 7, 8, 7, 4, 2] 2 (by decide)
                        (sides [2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2] 0 (by decide)
                          tile0789
                          (sides [7, 2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2] 6 (by decide)
                            (sides [6, 7, 2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2] 4 (by decide)
                              tile0790
                              (sides [11, 6, 7, 2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2] 5 (by decide)
                                (sides [5, 11, 6, 7, 2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2] 1 (by decide)
                                  tile0791
                                  tile0792)
                                tile0793))
                            tile0794))
                        (sides [9, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2] 3 (by decide)
                          (sides [3, 9, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2] 6 (by decide)
                            (sides [6, 3, 9, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2] 0 (by decide)
                              tile0795
                              tile0796)
                            tile0797)
                          (sides [10, 9, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2] 0 (by decide)
                            tile0798
                            tile0799)))
                      (sides [11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 4 (by decide)
                        (sides [4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 2 (by decide)
                          (sides [2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 0 (by decide)
                            (sides [0, 2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 5 (by decide)
                              (sides [5, 0, 2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 3 (by decide)
                                tile0800
                                tile0801)
                              tile0802)
                            (sides [7, 2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 5 (by decide)
                              (sides [5, 7, 2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 1 (by decide)
                                tile0803
                                tile0804)
                              tile0805))
                          (sides [9, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 3 (by decide)
                            (sides [3, 9, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 3 (by decide)
                              tile0806
                              (sides [10, 3, 9, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 0 (by decide)
                                tile0807
                                tile0808))
                            (sides [10, 9, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 1 (by decide)
                              tile0809
                              tile0810)))
                        (sides [11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 3 (by decide)
                          (sides [3, 11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 2 (by decide)
                            (sides [2, 3, 11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 0 (by decide)
                              tile0811
                              tile0812)
                            tile0813)
                          (sides [10, 11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 0 (by decide)
                            (sides [0, 10, 11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2] 1 (by decide)
                              tile0814
                              tile0815)
                            tile0816))))
                    (sides [13, 1, 9, 1, 7, 8, 7, 4, 2] 0 (by decide)
                      (sides [0, 13, 1, 9, 1, 7, 8, 7, 4, 2] 2 (by decide)
                        tile0817
                        tile0818)
                      (sides [7, 13, 1, 9, 1, 7, 8, 7, 4, 2] 2 (by decide)
                        tile0819
                        tile0820)))
                  (sides [8, 9, 1, 7, 8, 7, 4, 2] 6 (by decide)
                    (sides [6, 8, 9, 1, 7, 8, 7, 4, 2] 0 (by decide)
                      (sides [0, 6, 8, 9, 1, 7, 8, 7, 4, 2] 2 (by decide)
                        (sides [2, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2] 4 (by decide)
                          tile0821
                          (sides [11, 2, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2] 4 (by decide)
                            tile0822
                            tile0823))
                        (sides [9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2] 4 (by decide)
                          (sides [4, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2] 6 (by decide)
                            tile0824
                            tile0825)
                          (sides [11, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2] 4 (by decide)
                            (sides [4, 11, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2] 5 (by decide)
                              (sides [5, 4, 11, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2] 6 (by decide)
                                tile0826
                                tile0827)
                              tile0828)
                            (sides [11, 11, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2] 4 (by decide)
                              tile0829
                              tile0830))))
                      (sides [7, 6, 8, 9, 1, 7, 8, 7, 4, 2] 2 (by decide)
                        tile0831
                        (sides [9, 7, 6, 8, 9, 1, 7, 8, 7, 4, 2] 4 (by decide)
                          tile0832
                          (sides [11, 9, 7, 6, 8, 9, 1, 7, 8, 7, 4, 2] 1 (by decide)
                            (sides [1, 11, 9, 7, 6, 8, 9, 1, 7, 8, 7, 4, 2] 4 (by decide)
                              tile0833
                              tile0834)
                            tile0835))))
                    tile0836)))
              (sides [8, 7, 8, 7, 4, 2] 2 (by decide)
                tile0837
                (sides [9, 8, 7, 8, 7, 4, 2] 1 (by decide)
                  (sides [1, 9, 8, 7, 8, 7, 4, 2] 0 (by decide)
                    tile0838
                    tile0839)
                  tile0840))))))
      (sides [11, 2] 4 (by decide)
        (sides [4, 11, 2] 0 (by decide)
          (sides [0, 4, 11, 2] 6 (by decide)
            (sides [6, 0, 4, 11, 2] 2 (by decide)
              (sides [2, 6, 0, 4, 11, 2] 1 (by decide)
                (sides [1, 2, 6, 0, 4, 11, 2] 4 (by decide)
                  (sides [4, 1, 2, 6, 0, 4, 11, 2] 1 (by decide)
                    tile0841
                    (sides [8, 4, 1, 2, 6, 0, 4, 11, 2] 5 (by decide)
                      tile0842
                      (sides [12, 8, 4, 1, 2, 6, 0, 4, 11, 2] 3 (by decide)
                        tile0843
                        tile0844)))
                  tile0845)
                (sides [8, 2, 6, 0, 4, 11, 2] 0 (by decide)
                  (sides [0, 8, 2, 6, 0, 4, 11, 2] 0 (by decide)
                    (sides [0, 0, 8, 2, 6, 0, 4, 11, 2] 2 (by decide)
                      (sides [2, 0, 0, 8, 2, 6, 0, 4, 11, 2] 0 (by decide)
                        tile0846
                        tile0847)
                      (sides [9, 0, 0, 8, 2, 6, 0, 4, 11, 2] 1 (by decide)
                        (sides [1, 9, 0, 0, 8, 2, 6, 0, 4, 11, 2] 4 (by decide)
                          (sides [4, 1, 9, 0, 0, 8, 2, 6, 0, 4, 11, 2] 3 (by decide)
                            (sides [3, 4, 1, 9, 0, 0, 8, 2, 6, 0, 4, 11, 2] 0 (by decide)
                              tile0848
                              tile0849)
                            tile0850)
                          tile0851)
                        (sides [8, 9, 0, 0, 8, 2, 6, 0, 4, 11, 2] 0 (by decide)
                          tile0852
                          tile0853)))
                    (sides [7, 0, 8, 2, 6, 0, 4, 11, 2] 1 (by decide)
                      (sides [1, 7, 0, 8, 2, 6, 0, 4, 11, 2] 2 (by decide)
                        tile0854
                        (sides [9, 1, 7, 0, 8, 2, 6, 0, 4, 11, 2] 4 (by decide)
                          (sides [4, 9, 1, 7, 0, 8, 2, 6, 0, 4, 11, 2] 3 (by decide)
                            (sides [3, 4, 9, 1, 7, 0, 8, 2, 6, 0, 4, 11, 2] 1 (by decide)
                              tile0855
                              tile0856)
                            tile0857)
                          tile0858))
                      (sides [8, 7, 0, 8, 2, 6, 0, 4, 11, 2] 2 (by decide)
                        tile0859
                        tile0860)))
                  (sides [7, 8, 2, 6, 0, 4, 11, 2] 4 (by decide)
                    (sides [4, 7, 8, 2, 6, 0, 4, 11, 2] 1 (by decide)
                      (sides [1, 4, 7, 8, 2, 6, 0, 4, 11, 2] 2 (by decide)
                        tile0861
                        (sides [9, 1, 4, 7, 8, 2, 6, 0, 4, 11, 2] 0 (by decide)
                          (sides [0, 9, 1, 4, 7, 8, 2, 6, 0, 4, 11, 2] 1 (by decide)
                            tile0862
                            tile0863)
                          tile0864))
                      tile0865)
                    tile0866)))
              (sides [9, 6, 0, 4, 11, 2] 1 (by decide)
                tile0867
                (sides [8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                  (sides [0, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                    (sides [0, 0, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                      tile0868
                      (sides [8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                        (sides [0, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                          (sides [4, 0, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 5 (by decide)
                            (sides [5, 4, 0, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 2 (by decide)
                              tile0869
                              (sides [9, 5, 4, 0, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                                tile0870
                                tile0871))
                            tile0872)
                          tile0873)
                        (sides [7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                          (sides [4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 2 (by decide)
                            (sides [2, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                              (sides [1, 2, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                                tile0874
                                tile0875)
                              tile0876)
                            (sides [9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 5 (by decide)
                              (sides [5, 9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                                (sides [4, 5, 9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                                  tile0877
                                  (sides [8, 4, 5, 9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                                    tile0878
                                    tile0879))
                                (sides [11, 5, 9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                                  tile0880
                                  tile0881))
                              tile0882))
                          tile0883)))
                    (sides [7, 0, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                      (sides [1, 7, 0, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                        (sides [4, 1, 7, 0, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                          (sides [3, 4, 1, 7, 0, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                            tile0884
                            (sides [8, 3, 4, 1, 7, 0, 8, 9, 6, 0, 4, 11, 2] 2 (by decide)
                              (sides [2, 8, 3, 4, 1, 7, 0, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                                tile0885
                                tile0886)
                              tile0887))
                          tile0888)
                        tile0889)
                      (sides [8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                        (sides [4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 2 (by decide)
                          (sides [2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                            (sides [1, 2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                              (sides [0, 1, 2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                                (sides [3, 0, 1, 2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 2 (by decide)
                                  tile0890
                                  tile0891)
                                tile0892)
                              (sides [7, 1, 2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                                tile0893
                                tile0894))
                            tile0895)
                          (sides [9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                            (sides [3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                              (sides [1, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                                (sides [4, 1, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                                  tile0896
                                  (sides [10, 4, 1, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 5 (by decide)
                                    tile0897
                                    tile0898))
                                tile0899)
                              (sides [8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                                (sides [4, 8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 5 (by decide)
                                  (sides [5, 4, 8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                                    tile0900
                                    tile0901)
                                  tile0902)
                                (sides [11, 8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 5 (by decide)
                                  (sides [5, 11, 8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                                    tile0903
                                    tile0904)
                                  tile0905)))
                            (sides [10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                              (sides [3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                                (sides [4, 3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 5 (by decide)
                                  (sides [5, 4, 3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                                    (sides [1, 5, 4, 3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                                      tile0906
                                      tile0907)
                                    (sides [8, 5, 4, 3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                                      tile0908
                                      tile0909))
                                  tile0910)
                                tile0911)
                              tile0912)))
                        (sides [11, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                          (sides [4, 11, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                            tile0913
                            tile0914)
                          tile0915))))
                  (sides [7, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                    (sides [1, 7, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                      (sides [4, 1, 7, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                        (sides [3, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                          tile0916
                          (sides [8, 3, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2] 3 (by decide)
                            tile0917
                            (sides [10, 8, 3, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                              tile0918
                              tile0919)))
                        (sides [10, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                          tile0920
                          (sides [8, 10, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                            tile0921
                            tile0922)))
                      tile0923)
                    (sides [8, 7, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                      (sides [4, 8, 7, 8, 9, 6, 0, 4, 11, 2] 0 (by decide)
                        (sides [0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                          (sides [4, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                            (sides [1, 4, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2] 2 (by decide)
                              tile0924
                              (sides [9, 1, 4, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2] 6 (by decide)
                                tile0925
                                (sides [13, 9, 1, 4, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2] 5 (by decide)
                                  tile0926
                                  tile0927)))
                            tile0928)
                          (sides [11, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2] 1 (by decide)
                            tile0929
                            tile0930))
                        (sides [7, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2] 4 (by decide)
                          tile0931
                          tile0932))
                      tile0933)))))
            (sides [13, 0, 4, 11, 2] 1 (by decide)
              (sides [1, 13, 0, 4, 11, 2] 3 (by decide)
                (sides [3, 1, 13, 0, 4, 11, 2] 3 (by decide)
                  tile0934
                  (sides [10, 3, 1, 13, 0, 4, 11, 2] 6 (by decide)
                    (sides [6, 10, 3, 1, 13, 0, 4, 11, 2] 1 (by decide)
                      tile0935
                      tile0936)
                    tile0937))
                tile0938)
              (sides [8, 13, 0, 4, 11, 2] 0 (by decide)
                (sides [0, 8, 13, 0, 4, 11, 2] 1 (by decide)
                  (sides [1, 0, 8, 13, 0, 4, 11, 2] 3 (by decide)
                    (sides [3, 1, 0, 8, 13, 0, 4, 11, 2] 3 (by decide)
                      tile0939
                      (sides [10, 3, 1, 0, 8, 13, 0, 4, 11, 2] 4 (by decide)
                        tile0940
                        tile0941))
                    (sides [10, 1, 0, 8, 13, 0, 4, 11, 2] 4 (by decide)
                      (sides [4, 10, 1, 0, 8, 13, 0, 4, 11, 2] 0 (by decide)
                        tile0942
                        tile0943)
                      tile0944))
                  (sides [8, 0, 8, 13, 0, 4, 11, 2] 4 (by decide)
                    (sides [4, 8, 0, 8, 13, 0, 4, 11, 2] 2 (by decide)
                      tile0945
                      (sides [9, 4, 8, 0, 8, 13, 0, 4, 11, 2] 0 (by decide)
                        tile0946
                        (sides [7, 9, 4, 8, 0, 8, 13, 0, 4, 11, 2] 1 (by decide)
                          tile0947
                          tile0948)))
                    tile0949))
                (sides [7, 8, 13, 0, 4, 11, 2] 1 (by decide)
                  (sides [1, 7, 8, 13, 0, 4, 11, 2] 3 (by decide)
                    (sides [3, 1, 7, 8, 13, 0, 4, 11, 2] 3 (by decide)
                      tile0950
                      (sides [10, 3, 1, 7, 8, 13, 0, 4, 11, 2] 4 (by decide)
                        tile0951
                        tile0952))
                    (sides [10, 1, 7, 8, 13, 0, 4, 11, 2] 4 (by decide)
                      (sides [4, 10, 1, 7, 8, 13, 0, 4, 11, 2] 2 (by decide)
                        tile0953
                        (sides [9, 4, 10, 1, 7, 8, 13, 0, 4, 11, 2] 1 (by decide)
                          tile0954
                          (sides [8, 9, 4, 10, 1, 7, 8, 13, 0, 4, 11, 2] 4 (by decide)
                            tile0955
                            tile0956)))
                      tile0957))
                  (sides [8, 7, 8, 13, 0, 4, 11, 2] 4 (by decide)
                    (sides [4, 8, 7, 8, 13, 0, 4, 11, 2] 2 (by decide)
                      tile0958
                      (sides [9, 4, 8, 7, 8, 13, 0, 4, 11, 2] 0 (by decide)
                        (sides [0, 9, 4, 8, 7, 8, 13, 0, 4, 11, 2] 1 (by decide)
                          tile0959
                          tile0960)
                        tile0961))
                    tile0962)))))
          (sides [7, 4, 11, 2] 1 (by decide)
            (sides [1, 7, 4, 11, 2] 1 (by decide)
              (sides [1, 1, 7, 4, 11, 2] 2 (by decide)
                (sides [2, 1, 1, 7, 4, 11, 2] 3 (by decide)
                  tile0963
                  tile0964)
                tile0965)
              (sides [8, 1, 7, 4, 11, 2] 3 (by decide)
                (sides [3, 8, 1, 7, 4, 11, 2] 2 (by decide)
                  (sides [2, 3, 8, 1, 7, 4, 11, 2] 4 (by decide)
                    (sides [4, 2, 3, 8, 1, 7, 4, 11, 2] 0 (by decide)
                      tile0966
                      tile0967)
                    tile0968)
                  tile0969)
                (sides [10, 8, 1, 7, 4, 11, 2] 3 (by decide)
                  (sides [3, 10, 8, 1, 7, 4, 11, 2] 2 (by decide)
                    (sides [2, 3, 10, 8, 1, 7, 4, 11, 2] 4 (by decide)
                      (sides [4, 2, 3, 10, 8, 1, 7, 4, 11, 2] 1 (by decide)
                        tile0970
                        tile0971)
                      tile0972)
                    tile0973)
                  tile0974)))
            (sides [8, 7, 4, 11, 2] 0 (by decide)
              (sides [0, 8, 7, 4, 11, 2] 1 (by decide)
                (sides [1, 0, 8, 7, 4, 11, 2] 4 (by decide)
                  (sides [4, 1, 0, 8, 7, 4, 11, 2] 2 (by decide)
                    (sides [2, 4, 1, 0, 8, 7, 4, 11, 2] 0 (by decide)
                      tile0975
                      tile0976)
                    (sides [9, 4, 1, 0, 8, 7, 4, 11, 2] 6 (by decide)
                      (sides [6, 9, 4, 1, 0, 8, 7, 4, 11, 2] 1 (by decide)
                        tile0977
                        tile0978)
                      (sides [13, 9, 4, 1, 0, 8, 7, 4, 11, 2] 0 (by decide)
                        tile0979
                        tile0980)))
                  tile0981)
                tile0982)
              (sides [7, 8, 7, 4, 11, 2] 1 (by decide)
                (sides [1, 7, 8, 7, 4, 11, 2] 4 (by decide)
                  (sides [4, 1, 7, 8, 7, 4, 11, 2] 2 (by decide)
                    tile0983
                    tile0984)
                  tile0985)
                tile0986))))
        tile0987))
    (sides [9] 1 (by decide)
      (sides [1, 9] 3 (by decide)
        (sides [3, 1, 9] 3 (by decide)
          tile0988
          (sides [10, 3, 1, 9] 1 (by decide)
            tile0989
            (sides [8, 10, 3, 1, 9] 0 (by decide)
              tile0990
              (sides [7, 8, 10, 3, 1, 9] 1 (by decide)
                tile0991
                tile0992))))
        (sides [10, 1, 9] 1 (by decide)
          tile0993
          (sides [8, 10, 1, 9] 0 (by decide)
            tile0994
            (sides [7, 8, 10, 1, 9] 1 (by decide)
              tile0995
              tile0996))))
      (sides [8, 9] 0 (by decide)
        (sides [0, 8, 9] 0 (by decide)
          (sides [0, 0, 8, 9] 2 (by decide)
            (sides [2, 0, 0, 8, 9] 1 (by decide)
              (sides [1, 2, 0, 0, 8, 9] 2 (by decide)
                (sides [2, 1, 2, 0, 0, 8, 9] 0 (by decide)
                  tile0997
                  (sides [7, 2, 1, 2, 0, 0, 8, 9] 3 (by decide)
                    tile0998
                    (sides [10, 7, 2, 1, 2, 0, 0, 8, 9] 1 (by decide)
                      tile0999
                      tile1000)))
                tile1001)
              (sides [8, 2, 0, 0, 8, 9] 0 (by decide)
                (sides [0, 8, 2, 0, 0, 8, 9] 6 (by decide)
                  (sides [6, 0, 8, 2, 0, 0, 8, 9] 2 (by decide)
                    (sides [2, 6, 0, 8, 2, 0, 0, 8, 9] 4 (by decide)
                      (sides [4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 6 (by decide)
                        (sides [6, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 5 (by decide)
                          (sides [5, 6, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 3 (by decide)
                            (sides [3, 5, 6, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 2 (by decide)
                              tile1002
                              tile1003)
                            tile1004)
                          tile1005)
                        (sides [13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 5 (by decide)
                          (sides [5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 5 (by decide)
                            tile1006
                            (sides [12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 3 (by decide)
                              (sides [3, 12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                tile1007
                                (sides [11, 3, 12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 1 (by decide)
                                  tile1008
                                  (sides [8, 11, 3, 12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 3 (by decide)
                                    tile1009
                                    (sides [10, 8, 11, 3, 12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9] 1 (by decide)
                                      tile1010
                                      tile1011))))
                              tile1012))
                          tile1013))
                      (sides [11, 2, 6, 0, 8, 2, 0, 0, 8, 9] 1 (by decide)
                        tile1014
                        (sides [8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9] 4 (by decide)
                          (sides [4, 8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9] 5 (by decide)
                            (sides [5, 4, 8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9] 0 (by decide)
                              tile1015
                              (sides [7, 5, 4, 8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9] 3 (by decide)
                                (sides [3, 7, 5, 4, 8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9] 2 (by decide)
                                  tile1016
                                  tile1017)
                                tile1018))
                            tile1019)
                          tile1020)))
                    (sides [9, 6, 0, 8, 2, 0, 0, 8, 9] 1 (by decide)
                      tile1021
                      (sides [8, 9, 6, 0, 8, 2, 0, 0, 8, 9] 4 (by decide)
                        (sides [4, 8, 9, 6, 0, 8, 2, 0, 0, 8, 9] 6 (by decide)
                          tile1022
                          tile1023)
                        (sides [11, 8, 9, 6, 0, 8, 2, 0, 0, 8, 9] 1 (by decide)
                          tile1024
                          (sides [8, 11, 8, 9, 6, 0, 8, 2, 0, 0, 8, 9] 3 (by decide)
                            tile1025
                            tile1026)))))
                  (sides [13, 0, 8, 2, 0, 0, 8, 9] 4 (by decide)
                    tile1027
                    (sides [11, 13, 0, 8, 2, 0, 0, 8, 9] 4 (by decide)
                      tile1028
                      (sides [11, 11, 13, 0, 8, 2, 0, 0, 8, 9] 5 (by decide)
                        tile1029
                        tile1030))))
                (sides [7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                  (sides [4, 7, 8, 2, 0, 0, 8, 9] 2 (by decide)
                    (sides [2, 4, 7, 8, 2, 0, 0, 8, 9] 6 (by decide)
                      (sides [6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                        (sides [5, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                          tile1031
                          tile1032)
                        (sides [12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                          tile1033
                          (sides [11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                            (sides [1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                              (sides [3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                                tile1034
                                (sides [10, 3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                                  tile1035
                                  (sides [8, 10, 3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                                    tile1036
                                    (sides [8, 8, 10, 3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                      tile1037
                                      (sides [11, 8, 8, 10, 3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 0 (by decide)
                                        tile1038
                                        tile1039)))))
                              tile1040)
                            (sides [8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                              (sides [3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 2 (by decide)
                                (sides [2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 6 (by decide)
                                  (sides [6, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                    tile1041
                                    (sides [11, 6, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                                      (sides [5, 11, 6, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                        (sides [4, 5, 11, 6, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                                          tile1042
                                          tile1043)
                                        tile1044)
                                      tile1045))
                                  (sides [13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 0 (by decide)
                                    (sides [0, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                                      (sides [5, 0, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 6 (by decide)
                                        (sides [6, 5, 0, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                                          tile1046
                                          (sides [10, 6, 5, 0, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                                            tile1047
                                            tile1048))
                                        tile1049)
                                      tile1050)
                                    (sides [7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                                      (sides [5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                                        tile1051
                                        (sides [10, 5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                          tile1052
                                          (sides [11, 10, 5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 6 (by decide)
                                            (sides [6, 11, 10, 5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                                              tile1053
                                              (sides [8, 6, 11, 10, 5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                                tile1054
                                                tile1055))
                                            tile1056)))
                                      tile1057)))
                                (sides [9, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 0 (by decide)
                                  tile1058
                                  (sides [7, 9, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                    tile1059
                                    (sides [11, 7, 9, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                                      tile1060
                                      tile1061))))
                              (sides [10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                                (sides [3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                  (sides [4, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 6 (by decide)
                                    (sides [6, 4, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 0 (by decide)
                                      (sides [0, 6, 4, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                                        tile1062
                                        tile1063)
                                      tile1064)
                                    tile1065)
                                  (sides [11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 0 (by decide)
                                    (sides [0, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                                      (sides [5, 0, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                                        (sides [3, 5, 0, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 6 (by decide)
                                          tile1066
                                          tile1067)
                                        tile1068)
                                      tile1069)
                                    (sides [7, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                                      tile1070
                                      (sides [8, 7, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                                        (sides [3, 8, 7, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                                          (sides [5, 3, 8, 7, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                            tile1071
                                            tile1072)
                                          tile1073)
                                        tile1074))))
                                tile1075)))))
                      tile1076)
                    (sides [9, 4, 7, 8, 2, 0, 0, 8, 9] 6 (by decide)
                      (sides [6, 9, 4, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                        (sides [1, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                          tile1077
                          tile1078)
                        (sides [8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                          (sides [5, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9] 2 (by decide)
                            tile1079
                            (sides [9, 5, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9] 0 (by decide)
                              tile1080
                              tile1081))
                          (sides [12, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                            tile1082
                            (sides [11, 12, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9] 0 (by decide)
                              tile1083
                              (sides [7, 11, 12, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                                tile1084
                                tile1085)))))
                      tile1086))
                  (sides [11, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                    (sides [4, 11, 7, 8, 2, 0, 0, 8, 9] 2 (by decide)
                      (sides [2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                        (sides [1, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 0 (by decide)
                          (sides [0, 1, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                            tile1087
                            tile1088)
                          (sides [7, 1, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                            tile1089
                            tile1090))
                        (sides [8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 0 (by decide)
                          (sides [0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                            (sides [3, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 2 (by decide)
                              (sides [2, 3, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                                (sides [5, 2, 3, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                  tile1091
                                  tile1092)
                                tile1093)
                              tile1094)
                            (sides [10, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                              (sides [3, 10, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                                (sides [5, 3, 10, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                                  tile1095
                                  tile1096)
                                tile1097)
                              tile1098))
                          (sides [7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                            (sides [4, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                              (sides [3, 4, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 2 (by decide)
                                (sides [2, 3, 4, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                                  tile1099
                                  tile1100)
                                tile1101)
                              tile1102)
                            (sides [11, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                              (sides [3, 11, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9] 2 (by decide)
                                tile1103
                                tile1104)
                              tile1105))))
                      (sides [9, 4, 11, 7, 8, 2, 0, 0, 8, 9] 1 (by decide)
                        tile1106
                        (sides [8, 9, 4, 11, 7, 8, 2, 0, 0, 8, 9] 4 (by decide)
                          (sides [4, 8, 9, 4, 11, 7, 8, 2, 0, 0, 8, 9] 5 (by decide)
                            (sides [5, 4, 8, 9, 4, 11, 7, 8, 2, 0, 0, 8, 9] 0 (by decide)
                              tile1107
                              (sides [7, 5, 4, 8, 9, 4, 11, 7, 8, 2, 0, 0, 8, 9] 3 (by decide)
                                tile1108
                                tile1109))
                            tile1110)
                          tile1111)))
                    tile1112))))
            (sides [9, 0, 0, 8, 9] 1 (by decide)
              tile1113
              (sides [8, 9, 0, 0, 8, 9] 0 (by decide)
                (sides [0, 8, 9, 0, 0, 8, 9] 2 (by decide)
                  (sides [2, 0, 8, 9, 0, 0, 8, 9] 1 (by decide)
                    tile1114
                    tile1115)
                  tile1116)
                (sides [7, 8, 9, 0, 0, 8, 9] 2 (by decide)
                  (sides [2, 7, 8, 9, 0, 0, 8, 9] 1 (by decide)
                    tile1117
                    (sides [8, 2, 7, 8, 9, 0, 0, 8, 9] 1 (by decide)
                      tile1118
                      (sides [8, 8, 2, 7, 8, 9, 0, 0, 8, 9] 3 (by decide)
                        tile1119
                        tile1120)))
                  tile1121))))
          (sides [7, 0, 8, 9] 2 (by decide)
            (sides [2, 7, 0, 8, 9] 1 (by decide)
              (sides [1, 2, 7, 0, 8, 9] 2 (by decide)
                (sides [2, 1, 2, 7, 0, 8, 9] 3 (by decide)
                  (sides [3, 2, 1, 2, 7, 0, 8, 9] 4 (by decide)
                    (sides [4, 3, 2, 1, 2, 7, 0, 8, 9] 6 (by decide)
                      (sides [6, 4, 3, 2, 1, 2, 7, 0, 8, 9] 1 (by decide)
                        tile1122
                        tile1123)
                      tile1124)
                    (sides [11, 3, 2, 1, 2, 7, 0, 8, 9] 1 (by decide)
                      tile1125
                      (sides [8, 11, 3, 2, 1, 2, 7, 0, 8, 9] 4 (by decide)
                        (sides [4, 8, 11, 3, 2, 1, 2, 7, 0, 8, 9] 6 (by decide)
                          (sides [6, 4, 8, 11, 3, 2, 1, 2, 7, 0, 8, 9] 3 (by decide)
                            tile1126
                            tile1127)
                          tile1128)
                        tile1129)))
                  (sides [10, 2, 1, 2, 7, 0, 8, 9] 1 (by decide)
                    (sides [1, 10, 2, 1, 2, 7, 0, 8, 9] 0 (by decide)
                      tile1130
                      tile1131)
                    (sides [8, 10, 2, 1, 2, 7, 0, 8, 9] 0 (by decide)
                      (sides [0, 8, 10, 2, 1, 2, 7, 0, 8, 9] 1 (by decide)
                        tile1132
                        tile1133)
                      (sides [7, 8, 10, 2, 1, 2, 7, 0, 8, 9] 1 (by decide)
                        tile1134
                        (sides [8, 7, 8, 10, 2, 1, 2, 7, 0, 8, 9] 6 (by decide)
                          tile1135
                          tile1136)))))
                (sides [9, 1, 2, 7, 0, 8, 9] 1 (by decide)
                  tile1137
                  (sides [8, 9, 1, 2, 7, 0, 8, 9] 0 (by decide)
                    tile1138
                    tile1139)))
              (sides [8, 2, 7, 0, 8, 9] 4 (by decide)
                (sides [4, 8, 2, 7, 0, 8, 9] 0 (by decide)
                  (sides [0, 4, 8, 2, 7, 0, 8, 9] 2 (by decide)
                    (sides [2, 0, 4, 8, 2, 7, 0, 8, 9] 6 (by decide)
                      (sides [6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                        tile1140
                        (sides [11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                          (sides [1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 5 (by decide)
                            (sides [5, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                              tile1141
                              tile1142)
                            (sides [12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 3 (by decide)
                              (sides [3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 3 (by decide)
                                tile1143
                                (sides [10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 6 (by decide)
                                  (sides [6, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                    tile1144
                                    tile1145)
                                  (sides [13, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 5 (by decide)
                                    (sides [5, 13, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 5 (by decide)
                                      tile1146
                                      (sides [12, 5, 13, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                        tile1147
                                        (sides [11, 12, 5, 13, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                                          tile1148
                                          tile1149)))
                                    tile1150)))
                              (sides [10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                                (sides [1, 10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 3 (by decide)
                                  (sides [3, 1, 10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                    tile1151
                                    tile1152)
                                  tile1153)
                                (sides [8, 10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 0 (by decide)
                                  (sides [0, 8, 10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 3 (by decide)
                                    tile1154
                                    tile1155)
                                  tile1156))))
                          (sides [8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 0 (by decide)
                            (sides [0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 5 (by decide)
                              tile1157
                              (sides [12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 3 (by decide)
                                (sides [3, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 2 (by decide)
                                  (sides [2, 3, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 6 (by decide)
                                    tile1158
                                    (sides [13, 2, 3, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 5 (by decide)
                                      tile1159
                                      tile1160))
                                  (sides [9, 3, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                    tile1161
                                    tile1162))
                                (sides [10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 3 (by decide)
                                  (sides [3, 10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                    (sides [4, 3, 10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 6 (by decide)
                                      (sides [6, 4, 3, 10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                                        tile1163
                                        tile1164)
                                      tile1165)
                                    (sides [11, 3, 10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                                      tile1166
                                      tile1167))
                                  tile1168)))
                            (sides [7, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 3 (by decide)
                              tile1169
                              (sides [10, 7, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 3 (by decide)
                                (sides [3, 10, 7, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 5 (by decide)
                                  tile1170
                                  (sides [12, 3, 10, 7, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                    tile1171
                                    tile1172))
                                tile1173)))))
                      (sides [13, 2, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                        tile1174
                        (sides [11, 13, 2, 0, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                          tile1175
                          tile1176)))
                    (sides [9, 0, 4, 8, 2, 7, 0, 8, 9] 6 (by decide)
                      (sides [6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                        (sides [1, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                          tile1177
                          (sides [11, 1, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                            tile1178
                            tile1179))
                        (sides [8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 3 (by decide)
                          (sides [3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 2 (by decide)
                            (sides [2, 3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                              tile1180
                              (sides [11, 2, 3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 5 (by decide)
                                tile1181
                                (sides [12, 11, 2, 3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                  (sides [4, 12, 11, 2, 3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 6 (by decide)
                                    tile1182
                                    tile1183)
                                  tile1184)))
                            tile1185)
                          (sides [10, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 0 (by decide)
                            (sides [0, 10, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                              tile1186
                              (sides [11, 0, 10, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                                tile1187
                                tile1188))
                            (sides [7, 10, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                              tile1189
                              tile1190))))
                      tile1191))
                  (sides [7, 4, 8, 2, 7, 0, 8, 9] 2 (by decide)
                    (sides [2, 7, 4, 8, 2, 7, 0, 8, 9] 6 (by decide)
                      (sides [6, 2, 7, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                        (sides [1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                          tile1192
                          (sides [11, 1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9] 5 (by decide)
                            (sides [5, 11, 1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9] 6 (by decide)
                              tile1193
                              (sides [13, 5, 11, 1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9] 0 (by decide)
                                tile1194
                                tile1195))
                            (sides [12, 11, 1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9] 5 (by decide)
                              tile1196
                              tile1197)))
                        (sides [8, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                          tile1198
                          (sides [11, 8, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9] 0 (by decide)
                            (sides [0, 11, 8, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9] 6 (by decide)
                              tile1199
                              tile1200)
                            (sides [7, 11, 8, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                              tile1201
                              tile1202))))
                      tile1203)
                    (sides [9, 7, 4, 8, 2, 7, 0, 8, 9] 6 (by decide)
                      (sides [6, 9, 7, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                        (sides [1, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                          tile1204
                          (sides [11, 1, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                            tile1205
                            tile1206))
                        (sides [8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9] 4 (by decide)
                          tile1207
                          (sides [11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9] 0 (by decide)
                            (sides [0, 11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9] 2 (by decide)
                              (sides [2, 0, 11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                                tile1208
                                tile1209)
                              tile1210)
                            (sides [7, 11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9] 2 (by decide)
                              (sides [2, 7, 11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9] 1 (by decide)
                                tile1211
                                tile1212)
                              tile1213))))
                      tile1214)))
                (sides [11, 8, 2, 7, 0, 8, 9] 4 (by decide)
                  (sides [4, 11, 8, 2, 7, 0, 8, 9] 0 (by decide)
                    (sides [0, 4, 11, 8, 2, 7, 0, 8, 9] 4 (by decide)
                      (sides [4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 2 (by decide)
                        (sides [2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 1 (by decide)
                          (sides [1, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                            (sides [6, 1, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 5 (by decide)
                              (sides [5, 6, 1, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                tile1215
                                tile1216)
                              tile1217)
                            tile1218)
                          (sides [8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                            (sides [6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 0 (by decide)
                              (sides [0, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 5 (by decide)
                                (sides [5, 0, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                  (sides [4, 5, 0, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                                    tile1219
                                    tile1220)
                                  (sides [11, 5, 0, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                                    tile1221
                                    tile1222))
                                tile1223)
                              (sides [7, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                (sides [4, 7, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                                  tile1224
                                  tile1225)
                                tile1226))
                            (sides [13, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 0 (by decide)
                              tile1227
                              tile1228)))
                        (sides [9, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 1 (by decide)
                          tile1229
                          (sides [8, 9, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                            (sides [6, 8, 9, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9] 3 (by decide)
                              tile1230
                              tile1231)
                            tile1232)))
                      (sides [11, 0, 4, 11, 8, 2, 7, 0, 8, 9] 1 (by decide)
                        tile1233
                        (sides [8, 11, 0, 4, 11, 8, 2, 7, 0, 8, 9] 2 (by decide)
                          (sides [2, 8, 11, 0, 4, 11, 8, 2, 7, 0, 8, 9] 4 (by decide)
                            tile1234
                            tile1235)
                          tile1236)))
                    (sides [7, 4, 11, 8, 2, 7, 0, 8, 9] 4 (by decide)
                      (sides [4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 1 (by decide)
                        (sides [1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 2 (by decide)
                          (sides [2, 1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                            (sides [6, 2, 1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                              tile1237
                              (sides [13, 6, 2, 1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                (sides [4, 13, 6, 2, 1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 5 (by decide)
                                  tile1238
                                  tile1239)
                                tile1240))
                            tile1241)
                          tile1242)
                        (sides [8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 2 (by decide)
                          (sides [2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                            (sides [6, 2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 0 (by decide)
                              (sides [0, 6, 2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                (sides [4, 0, 6, 2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                                  tile1243
                                  tile1244)
                                tile1245)
                              (sides [7, 6, 2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 4 (by decide)
                                tile1246
                                tile1247))
                            tile1248)
                          (sides [9, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9] 6 (by decide)
                            tile1249
                            tile1250)))
                      tile1251))
                  tile1252)))
            (sides [9, 7, 0, 8, 9] 1 (by decide)
              tile1253
              (sides [8, 9, 7, 0, 8, 9] 4 (by decide)
                (sides [4, 8, 9, 7, 0, 8, 9] 0 (by decide)
                  (sides [0, 4, 8, 9, 7, 0, 8, 9] 2 (by decide)
                    (sides [2, 0, 4, 8, 9, 7, 0, 8, 9] 1 (by decide)
                      tile1254
                      (sides [8, 2, 0, 4, 8, 9, 7, 0, 8, 9] 6 (by decide)
                        tile1255
                        tile1256))
                    tile1257)
                  (sides [7, 4, 8, 9, 7, 0, 8, 9] 2 (by decide)
                    (sides [2, 7, 4, 8, 9, 7, 0, 8, 9] 1 (by decide)
                      tile1258
                      (sides [8, 2, 7, 4, 8, 9, 7, 0, 8, 9] 6 (by decide)
                        tile1259
                        tile1260))
                    tile1261))
                tile1262))))
        (sides [7, 8, 9] 4 (by decide)
          (sides [4, 7, 8, 9] 2 (by decide)
            (sides [2, 4, 7, 8, 9] 1 (by decide)
              (sides [1, 2, 4, 7, 8, 9] 0 (by decide)
                (sides [0, 1, 2, 4, 7, 8, 9] 1 (by decide)
                  (sides [1, 0, 1, 2, 4, 7, 8, 9] 3 (by decide)
                    tile1263
                    (sides [10, 1, 0, 1, 2, 4, 7, 8, 9] 0 (by decide)
                      tile1264
                      tile1265))
                  (sides [8, 0, 1, 2, 4, 7, 8, 9] 2 (by decide)
                    (sides [2, 8, 0, 1, 2, 4, 7, 8, 9] 0 (by decide)
                      (sides [0, 2, 8, 0, 1, 2, 4, 7, 8, 9] 6 (by decide)
                        (sides [6, 0, 2, 8, 0, 1, 2, 4, 7, 8, 9] 4 (by decide)
                          tile1266
                          (sides [11, 6, 0, 2, 8, 0, 1, 2, 4, 7, 8, 9] 1 (by decide)
                            tile1267
                            (sides [8, 11, 6, 0, 2, 8, 0, 1, 2, 4, 7, 8, 9] 2 (by decide)
                              tile1268
                              tile1269)))
                        tile1270)
                      (sides [7, 2, 8, 0, 1, 2, 4, 7, 8, 9] 6 (by decide)
                        (sides [6, 7, 2, 8, 0, 1, 2, 4, 7, 8, 9] 4 (by decide)
                          tile1271
                          (sides [11, 6, 7, 2, 8, 0, 1, 2, 4, 7, 8, 9] 1 (by decide)
                            tile1272
                            (sides [8, 11, 6, 7, 2, 8, 0, 1, 2, 4, 7, 8, 9] 5 (by decide)
                              tile1273
                              tile1274)))
                        tile1275))
                    tile1276))
                (sides [7, 1, 2, 4, 7, 8, 9] 1 (by decide)
                  (sides [1, 7, 1, 2, 4, 7, 8, 9] 3 (by decide)
                    tile1277
                    tile1278)
                  (sides [8, 7, 1, 2, 4, 7, 8, 9] 2 (by decide)
                    (sides [2, 8, 7, 1, 2, 4, 7, 8, 9] 0 (by decide)
                      (sides [0, 2, 8, 7, 1, 2, 4, 7, 8, 9] 6 (by decide)
                        (sides [6, 0, 2, 8, 7, 1, 2, 4, 7, 8, 9] 4 (by decide)
                          tile1279
                          tile1280)
                        tile1281)
                      tile1282)
                    tile1283)))
              (sides [8, 2, 4, 7, 8, 9] 0 (by decide)
                (sides [0, 8, 2, 4, 7, 8, 9] 0 (by decide)
                  (sides [0, 0, 8, 2, 4, 7, 8, 9] 2 (by decide)
                    (sides [2, 0, 0, 8, 2, 4, 7, 8, 9] 6 (by decide)
                      (sides [6, 2, 0, 0, 8, 2, 4, 7, 8, 9] 1 (by decide)
                        (sides [1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9] 4 (by decide)
                          tile1284
                          (sides [11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9] 0 (by decide)
                            (sides [0, 11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9] 6 (by decide)
                              tile1285
                              tile1286)
                            (sides [7, 11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9] 5 (by decide)
                              (sides [5, 7, 11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9] 4 (by decide)
                                tile1287
                                (sides [11, 5, 7, 11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9] 1 (by decide)
                                  tile1288
                                  tile1289))
                              tile1290)))
                        (sides [8, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9] 6 (by decide)
                          tile1291
                          tile1292))
                      tile1293)
                    (sides [9, 0, 0, 8, 2, 4, 7, 8, 9] 1 (by decide)
                      (sides [1, 9, 0, 0, 8, 2, 4, 7, 8, 9] 6 (by decide)
                        (sides [6, 1, 9, 0, 0, 8, 2, 4, 7, 8, 9] 4 (by decide)
                          tile1294
                          (sides [11, 6, 1, 9, 0, 0, 8, 2, 4, 7, 8, 9] 2 (by decide)
                            tile1295
                            tile1296))
                        tile1297)
                      (sides [8, 9, 0, 0, 8, 2, 4, 7, 8, 9] 6 (by decide)
                        (sides [6, 8, 9, 0, 0, 8, 2, 4, 7, 8, 9] 4 (by decide)
                          tile1298
                          (sides [11, 6, 8, 9, 0, 0, 8, 2, 4, 7, 8, 9] 0 (by decide)
                            (sides [0, 11, 6, 8, 9, 0, 0, 8, 2, 4, 7, 8, 9] 1 (by decide)
                              tile1299
                              tile1300)
                            tile1301))
                        tile1302)))
                  (sides [7, 0, 8, 2, 4, 7, 8, 9] 1 (by decide)
                    (sides [1, 7, 0, 8, 2, 4, 7, 8, 9] 2 (by decide)
                      (sides [2, 1, 7, 0, 8, 2, 4, 7, 8, 9] 6 (by decide)
                        (sides [6, 2, 1, 7, 0, 8, 2, 4, 7, 8, 9] 4 (by decide)
                          tile1303
                          (sides [11, 6, 2, 1, 7, 0, 8, 2, 4, 7, 8, 9] 5 (by decide)
                            (sides [5, 11, 6, 2, 1, 7, 0, 8, 2, 4, 7, 8, 9] 4 (by decide)
                              tile1304
                              tile1305)
                            tile1306))
                        tile1307)
                      tile1308)
                    (sides [8, 7, 0, 8, 2, 4, 7, 8, 9] 6 (by decide)
                      (sides [6, 8, 7, 0, 8, 2, 4, 7, 8, 9] 2 (by decide)
                        tile1309
                        tile1310)
                      tile1311)))
                (sides [7, 8, 2, 4, 7, 8, 9] 1 (by decide)
                  (sides [1, 7, 8, 2, 4, 7, 8, 9] 0 (by decide)
                    (sides [0, 1, 7, 8, 2, 4, 7, 8, 9] 6 (by decide)
                      (sides [6, 0, 1, 7, 8, 2, 4, 7, 8, 9] 2 (by decide)
                        tile1312
                        tile1313)
                      tile1314)
                    tile1315)
                  tile1316)))
            (sides [9, 4, 7, 8, 9] 1 (by decide)
              tile1317
              (sides [8, 9, 4, 7, 8, 9] 0 (by decide)
                (sides [0, 8, 9, 4, 7, 8, 9] 2 (by decide)
                  (sides [2, 0, 8, 9, 4, 7, 8, 9] 1 (by decide)
                    tile1318
                    tile1319)
                  tile1320)
                tile1321)))
          (sides [11, 7, 8, 9] 1 (by decide)
            tile1322
            (sides [8, 11, 7, 8, 9] 0 (by decide)
              (sides [0, 8, 11, 7, 8, 9] 4 (by decide)
                (sides [4, 0, 8, 11, 7, 8, 9] 2 (by decide)
                  (sides [2, 4, 0, 8, 11, 7, 8, 9] 0 (by decide)
                    (sides [0, 2, 4, 0, 8, 11, 7, 8, 9] 1 (by decide)
                      (sides [1, 0, 2, 4, 0, 8, 11, 7, 8, 9] 4 (by decide)
                        (sides [4, 1, 0, 2, 4, 0, 8, 11, 7, 8, 9] 6 (by decide)
                          (sides [6, 4, 1, 0, 2, 4, 0, 8, 11, 7, 8, 9] 2 (by decide)
                            (sides [2, 6, 4, 1, 0, 2, 4, 0, 8, 11, 7, 8, 9] 6 (by decide)
                              tile1323
                              tile1324)
                            tile1325)
                          tile1326)
                        tile1327)
                      (sides [8, 0, 2, 4, 0, 8, 11, 7, 8, 9] 4 (by decide)
                        (sides [4, 8, 0, 2, 4, 0, 8, 11, 7, 8, 9] 6 (by decide)
                          (sides [6, 4, 8, 0, 2, 4, 0, 8, 11, 7, 8, 9] 2 (by decide)
                            tile1328
                            tile1329)
                          tile1330)
                        tile1331))
                    (sides [7, 2, 4, 0, 8, 11, 7, 8, 9] 1 (by decide)
                      tile1332
                      tile1333))
                  tile1334)
                tile1335)
              tile1336))))))

end SPR.N8.Atlas566
