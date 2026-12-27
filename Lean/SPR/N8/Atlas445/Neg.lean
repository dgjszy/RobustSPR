import SPR.N8.Atlas445.Neg004

/-!
# Reassembling all Neg paths
-/

namespace SPR.N8.Atlas445

open Bounds445

set_option maxRecDepth 5000
set_option maxHeartbeats 40000000

private theorem nodeNeg0001 : Checked
    (route false [2, 1]) :=
  (sides [2, 1] 3 (by decide)
  (sides [3, 2, 1] 4 (by decide)
    (sides [4, 3, 2, 1] 0 (by decide)
      (sides [0, 4, 3, 2, 1] 1 (by decide)
        tileNeg0001
        (sides [8, 0, 4, 3, 2, 1] 3 (by decide)
          tileNeg0002
          tileNeg0003))
      (sides [7, 4, 3, 2, 1] 6 (by decide)
        (sides [6, 7, 4, 3, 2, 1] 1 (by decide)
          tileNeg0004
          (sides [8, 6, 7, 4, 3, 2, 1] 2 (by decide)
            tileNeg0005
            (sides [9, 8, 6, 7, 4, 3, 2, 1] 0 (by decide)
              (sides [0, 9, 8, 6, 7, 4, 3, 2, 1] 4 (by decide)
                tileNeg0006
                tileNeg0007)
              tileNeg0008)))
        tileNeg0009))
    tileNeg0010)
  (sides [10, 2, 1] 0 (by decide)
    tileNeg0011
    (sides [7, 10, 2, 1] 4 (by decide)
      (sides [4, 7, 10, 2, 1] 6 (by decide)
        (sides [6, 4, 7, 10, 2, 1] 3 (by decide)
          (sides [3, 6, 4, 7, 10, 2, 1] 1 (by decide)
            (sides [1, 3, 6, 4, 7, 10, 2, 1] 0 (by decide)
              tileNeg0012
              (sides [7, 1, 3, 6, 4, 7, 10, 2, 1] 2 (by decide)
                tileNeg0013
                (sides [9, 7, 1, 3, 6, 4, 7, 10, 2, 1] 4 (by decide)
                  tileNeg0014
                  (sides [11, 9, 7, 1, 3, 6, 4, 7, 10, 2, 1] 1 (by decide)
                    tileNeg0015
                    (sides [8, 11, 9, 7, 1, 3, 6, 4, 7, 10, 2, 1] 2 (by decide)
                      tileNeg0016
                      tileNeg0017)))))
            (sides [8, 3, 6, 4, 7, 10, 2, 1] 0 (by decide)
              tileNeg0018
              (sides [7, 8, 3, 6, 4, 7, 10, 2, 1] 2 (by decide)
                tileNeg0019
                (sides [9, 7, 8, 3, 6, 4, 7, 10, 2, 1] 4 (by decide)
                  tileNeg0020
                  (sides [11, 9, 7, 8, 3, 6, 4, 7, 10, 2, 1] 0 (by decide)
                    tileNeg0021
                    tileNeg0022)))))
          tileNeg0023)
        tileNeg0024)
      (sides [11, 7, 10, 2, 1] 6 (by decide)
        (sides [6, 11, 7, 10, 2, 1] 2 (by decide)
          tileNeg0025
          (sides [9, 6, 11, 7, 10, 2, 1] 1 (by decide)
            (sides [1, 9, 6, 11, 7, 10, 2, 1] 0 (by decide)
              tileNeg0026
              (sides [7, 1, 9, 6, 11, 7, 10, 2, 1] 3 (by decide)
                (sides [3, 7, 1, 9, 6, 11, 7, 10, 2, 1] 0 (by decide)
                  tileNeg0027
                  tileNeg0028)
                tileNeg0029))
            (sides [8, 9, 6, 11, 7, 10, 2, 1] 0 (by decide)
              tileNeg0030
              (sides [7, 8, 9, 6, 11, 7, 10, 2, 1] 3 (by decide)
                (sides [3, 7, 8, 9, 6, 11, 7, 10, 2, 1] 4 (by decide)
                  (sides [4, 3, 7, 8, 9, 6, 11, 7, 10, 2, 1] 0 (by decide)
                    tileNeg0031
                    (sides [7, 4, 3, 7, 8, 9, 6, 11, 7, 10, 2, 1] 1 (by decide)
                      tileNeg0032
                      tileNeg0033))
                  tileNeg0034)
                tileNeg0035))))
        tileNeg0036))))

private theorem nodeNeg0002 : Checked
    (route false [1, 6, 7, 4, 10, 9, 1]) :=
  (sides [1, 6, 7, 4, 10, 9, 1] 2 (by decide)
  (sides [2, 1, 6, 7, 4, 10, 9, 1] 3 (by decide)
    (sides [3, 2, 1, 6, 7, 4, 10, 9, 1] 0 (by decide)
      tileNeg0050
      (sides [7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 4 (by decide)
        (sides [4, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 6 (by decide)
          (sides [6, 4, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 0 (by decide)
            tileNeg0051
            (sides [7, 6, 4, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 1 (by decide)
              (sides [1, 7, 6, 4, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 2 (by decide)
                tileNeg0052
                tileNeg0053)
              tileNeg0054))
          tileNeg0055)
        (sides [11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 6 (by decide)
          (sides [6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 0 (by decide)
            tileNeg0056
            (sides [7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 1 (by decide)
              (sides [1, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 2 (by decide)
                tileNeg0057
                tileNeg0058)
              (sides [8, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 2 (by decide)
                (sides [2, 8, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 3 (by decide)
                  tileNeg0059
                  tileNeg0060)
                (sides [9, 8, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 3 (by decide)
                  tileNeg0061
                  (sides [10, 9, 8, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1] 4 (by decide)
                    tileNeg0062
                    tileNeg0063)))))
          tileNeg0064)))
    (sides [10, 2, 1, 6, 7, 4, 10, 9, 1] 0 (by decide)
      tileNeg0065
      (sides [7, 10, 2, 1, 6, 7, 4, 10, 9, 1] 4 (by decide)
        tileNeg0066
        (sides [11, 7, 10, 2, 1, 6, 7, 4, 10, 9, 1] 6 (by decide)
          (sides [6, 11, 7, 10, 2, 1, 6, 7, 4, 10, 9, 1] 0 (by decide)
            tileNeg0067
            (sides [7, 6, 11, 7, 10, 2, 1, 6, 7, 4, 10, 9, 1] 1 (by decide)
              tileNeg0068
              tileNeg0069))
          tileNeg0070))))
  (sides [9, 1, 6, 7, 4, 10, 9, 1] 3 (by decide)
    (sides [3, 9, 1, 6, 7, 4, 10, 9, 1] 4 (by decide)
      (sides [4, 3, 9, 1, 6, 7, 4, 10, 9, 1] 0 (by decide)
        tileNeg0071
        (sides [7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1] 6 (by decide)
          (sides [6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1] 1 (by decide)
            (sides [1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1] 2 (by decide)
              (sides [2, 1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1] 0 (by decide)
                tileNeg0072
                (sides [7, 2, 1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1] 6 (by decide)
                  (sides [6, 7, 2, 1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1] 3 (by decide)
                    tileNeg0073
                    tileNeg0074)
                  tileNeg0075))
              (sides [9, 1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1] 3 (by decide)
                tileNeg0076
                tileNeg0077))
            (sides [8, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1] 3 (by decide)
              tileNeg0078
              tileNeg0079))
          tileNeg0080))
      (sides [11, 3, 9, 1, 6, 7, 4, 10, 9, 1] 0 (by decide)
        tileNeg0081
        (sides [7, 11, 3, 9, 1, 6, 7, 4, 10, 9, 1] 6 (by decide)
          (sides [6, 7, 11, 3, 9, 1, 6, 7, 4, 10, 9, 1] 1 (by decide)
            (sides [1, 6, 7, 11, 3, 9, 1, 6, 7, 4, 10, 9, 1] 2 (by decide)
              tileNeg0082
              tileNeg0083)
            (sides [8, 6, 7, 11, 3, 9, 1, 6, 7, 4, 10, 9, 1] 3 (by decide)
              tileNeg0084
              tileNeg0085))
          tileNeg0086)))
    (sides [10, 9, 1, 6, 7, 4, 10, 9, 1] 0 (by decide)
      tileNeg0087
      (sides [7, 10, 9, 1, 6, 7, 4, 10, 9, 1] 4 (by decide)
        (sides [4, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1] 6 (by decide)
          (sides [6, 4, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1] 1 (by decide)
            (sides [1, 6, 4, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1] 2 (by decide)
              tileNeg0088
              tileNeg0089)
            tileNeg0090)
          tileNeg0091)
        (sides [11, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1] 6 (by decide)
          (sides [6, 11, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1] 1 (by decide)
            (sides [1, 6, 11, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1] 0 (by decide)
              tileNeg0092
              tileNeg0093)
            tileNeg0094)
          tileNeg0095)))))

private theorem nodeNeg0003 : Checked
    (route false [10, 9, 1]) :=
  (sides [10, 9, 1] 4 (by decide)
  (sides [4, 10, 9, 1] 0 (by decide)
    tileNeg0049
    (sides [7, 4, 10, 9, 1] 6 (by decide)
      (sides [6, 7, 4, 10, 9, 1] 1 (by decide)
        nodeNeg0002
        (sides [8, 6, 7, 4, 10, 9, 1] 3 (by decide)
          (sides [3, 8, 6, 7, 4, 10, 9, 1] 0 (by decide)
            (sides [0, 3, 8, 6, 7, 4, 10, 9, 1] 4 (by decide)
              tileNeg0096
              (sides [11, 0, 3, 8, 6, 7, 4, 10, 9, 1] 2 (by decide)
                tileNeg0097
                tileNeg0098))
            (sides [7, 3, 8, 6, 7, 4, 10, 9, 1] 4 (by decide)
              (sides [4, 7, 3, 8, 6, 7, 4, 10, 9, 1] 2 (by decide)
                tileNeg0099
                tileNeg0100)
              (sides [11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 2 (by decide)
                (sides [2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 0 (by decide)
                  (sides [0, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 1 (by decide)
                    (sides [1, 0, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 3 (by decide)
                      tileNeg0101
                      tileNeg0102)
                    (sides [8, 0, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 3 (by decide)
                      tileNeg0103
                      tileNeg0104))
                  (sides [7, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 1 (by decide)
                    (sides [1, 7, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 3 (by decide)
                      (sides [3, 1, 7, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 4 (by decide)
                        tileNeg0105
                        tileNeg0106)
                      (sides [10, 1, 7, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 4 (by decide)
                        tileNeg0107
                        tileNeg0108))
                    tileNeg0109))
                (sides [9, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 0 (by decide)
                  tileNeg0110
                  (sides [7, 9, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1] 3 (by decide)
                    tileNeg0111
                    tileNeg0112)))))
          (sides [10, 8, 6, 7, 4, 10, 9, 1] 2 (by decide)
            tileNeg0113
            tileNeg0114)))
      (sides [13, 7, 4, 10, 9, 1] 3 (by decide)
        (sides [3, 13, 7, 4, 10, 9, 1] 4 (by decide)
          tileNeg0115
          tileNeg0116)
        tileNeg0117)))
  (sides [11, 10, 9, 1] 0 (by decide)
    tileNeg0118
    (sides [7, 11, 10, 9, 1] 6 (by decide)
      (sides [6, 7, 11, 10, 9, 1] 1 (by decide)
        (sides [1, 6, 7, 11, 10, 9, 1] 2 (by decide)
          (sides [2, 1, 6, 7, 11, 10, 9, 1] 0 (by decide)
            tileNeg0119
            (sides [7, 2, 1, 6, 7, 11, 10, 9, 1] 3 (by decide)
              (sides [3, 7, 2, 1, 6, 7, 11, 10, 9, 1] 4 (by decide)
                (sides [4, 3, 7, 2, 1, 6, 7, 11, 10, 9, 1] 6 (by decide)
                  (sides [6, 4, 3, 7, 2, 1, 6, 7, 11, 10, 9, 1] 0 (by decide)
                    tileNeg0120
                    (sides [7, 6, 4, 3, 7, 2, 1, 6, 7, 11, 10, 9, 1] 1 (by decide)
                      tileNeg0121
                      tileNeg0122))
                  tileNeg0123)
                tileNeg0124)
              tileNeg0125))
          (sides [9, 1, 6, 7, 11, 10, 9, 1] 3 (by decide)
            (sides [3, 9, 1, 6, 7, 11, 10, 9, 1] 0 (by decide)
              tileNeg0126
              (sides [7, 3, 9, 1, 6, 7, 11, 10, 9, 1] 4 (by decide)
                (sides [4, 7, 3, 9, 1, 6, 7, 11, 10, 9, 1] 6 (by decide)
                  (sides [6, 4, 7, 3, 9, 1, 6, 7, 11, 10, 9, 1] 1 (by decide)
                    tileNeg0127
                    tileNeg0128)
                  tileNeg0129)
                tileNeg0130))
            (sides [10, 9, 1, 6, 7, 11, 10, 9, 1] 0 (by decide)
              tileNeg0131
              (sides [7, 10, 9, 1, 6, 7, 11, 10, 9, 1] 4 (by decide)
                tileNeg0132
                tileNeg0133))))
        (sides [8, 6, 7, 11, 10, 9, 1] 2 (by decide)
          (sides [2, 8, 6, 7, 11, 10, 9, 1] 0 (by decide)
            tileNeg0134
            (sides [7, 2, 8, 6, 7, 11, 10, 9, 1] 3 (by decide)
              (sides [3, 7, 2, 8, 6, 7, 11, 10, 9, 1] 4 (by decide)
                (sides [4, 3, 7, 2, 8, 6, 7, 11, 10, 9, 1] 0 (by decide)
                  tileNeg0135
                  (sides [7, 4, 3, 7, 2, 8, 6, 7, 11, 10, 9, 1] 1 (by decide)
                    (sides [1, 7, 4, 3, 7, 2, 8, 6, 7, 11, 10, 9, 1] 2 (by decide)
                      tileNeg0136
                      tileNeg0137)
                    (sides [8, 7, 4, 3, 7, 2, 8, 6, 7, 11, 10, 9, 1] 2 (by decide)
                      tileNeg0138
                      tileNeg0139)))
                tileNeg0140)
              tileNeg0141))
          tileNeg0142))
      tileNeg0143)))

/-- The full nonpositive projection branch. -/
theorem completeNeg : Checked
    (initial false) :=
  (sides [] 1 (by decide)
  (sides [1] 2 (by decide)
    nodeNeg0001
    (sides [9, 1] 3 (by decide)
      (sides [3, 9, 1] 4 (by decide)
        (sides [4, 3, 9, 1] 0 (by decide)
          (sides [0, 4, 3, 9, 1] 1 (by decide)
            tileNeg0037
            tileNeg0038)
          (sides [7, 4, 3, 9, 1] 6 (by decide)
            (sides [6, 7, 4, 3, 9, 1] 1 (by decide)
              (sides [1, 6, 7, 4, 3, 9, 1] 3 (by decide)
                tileNeg0039
                (sides [10, 1, 6, 7, 4, 3, 9, 1] 2 (by decide)
                  tileNeg0040
                  tileNeg0041))
              (sides [8, 6, 7, 4, 3, 9, 1] 0 (by decide)
                (sides [0, 8, 6, 7, 4, 3, 9, 1] 4 (by decide)
                  tileNeg0042
                  tileNeg0043)
                tileNeg0044))
            tileNeg0045))
        (sides [11, 3, 9, 1] 0 (by decide)
          tileNeg0046
          (sides [7, 11, 3, 9, 1] 3 (by decide)
            tileNeg0047
            tileNeg0048)))
      nodeNeg0003))
  (sides [8] 3 (by decide)
    (sides [3, 8] 4 (by decide)
      (sides [4, 3, 8] 2 (by decide)
        tileNeg0144
        (sides [9, 4, 3, 8] 1 (by decide)
          (sides [1, 9, 4, 3, 8] 0 (by decide)
            (sides [0, 1, 9, 4, 3, 8] 6 (by decide)
              tileNeg0145
              tileNeg0146)
            tileNeg0147)
          tileNeg0148))
      (sides [11, 3, 8] 3 (by decide)
        tileNeg0149
        (sides [10, 11, 3, 8] 6 (by decide)
          tileNeg0150
          tileNeg0151)))
    (sides [10, 8] 2 (by decide)
      (sides [2, 10, 8] 4 (by decide)
        (sides [4, 2, 10, 8] 1 (by decide)
          (sides [1, 4, 2, 10, 8] 0 (by decide)
            tileNeg0152
            tileNeg0153)
          tileNeg0154)
        (sides [11, 2, 10, 8] 0 (by decide)
          tileNeg0155
          tileNeg0156))
      (sides [9, 10, 8] 1 (by decide)
        (sides [1, 9, 10, 8] 4 (by decide)
          (sides [4, 1, 9, 10, 8] 2 (by decide)
            (sides [2, 4, 1, 9, 10, 8] 0 (by decide)
              tileNeg0157
              tileNeg0158)
            tileNeg0159)
          (sides [11, 1, 9, 10, 8] 2 (by decide)
            (sides [2, 11, 1, 9, 10, 8] 6 (by decide)
              (sides [6, 2, 11, 1, 9, 10, 8] 0 (by decide)
                tileNeg0160
                tileNeg0161)
              tileNeg0162)
            tileNeg0163))
        tileNeg0164))))

end SPR.N8.Atlas445
