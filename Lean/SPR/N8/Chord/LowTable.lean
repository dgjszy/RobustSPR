import SPR.N8.Certificate.Tree

/-!
# Low ratio in the switched-corner calculation

The rows are the integer terms after clearing positive factors.
The columns following the coefficient are the powers of A, w, c, u, v, r, m, f.
At each B i j branch, divide by coordinate i to the power j, then
check the face at one and the normalized derivative. L closes a branch
using comparisons between the remaining monomials.
-/

namespace SPR.N8.Back.Low

open Certificate.Sparse

def row (b : ℤ) (a w c u v r m f : ℕ) : ℕ × ℤ :=
  (a + 32 * (w + 32 * (c + 32 * (u + 32 * (v + 32 * (r + 32 * (m + 32 * f)))))),b)

/-- Coefficients in increasing lexicographic order of the exponents. -/
def terms : Terms :=
  [ row 4 0 0 0 0 0 0 0 2,
    row (-2) 0 0 0 0 0 0 0 3,
    row (-1) 0 0 0 0 0 2 0 1,
    row (-1) 0 0 0 1 3 1 0 2,
    row 1 0 0 0 2 2 2 1 1,
    row 2 0 1 0 0 0 0 0 1,
    row (-4) 0 1 0 0 0 0 0 2,
    row 2 0 1 0 0 0 0 0 3,
    row 1 0 2 0 0 2 2 0 3,
    row (-1) 0 2 0 2 4 2 1 3,
    row (-2) 0 2 2 0 2 2 1 3,
    row 1 0 2 2 0 4 2 1 3,
    row (-1) 0 2 2 1 3 1 0 2,
    row (-1) 0 4 4 2 2 2 1 1,
    row 1 0 4 4 2 4 2 1 3,
    row 1 0 4 4 2 4 4 1 3,
    row 2 1 4 4 1 0 1 1 0,
    row (-4) 1 4 4 1 0 1 1 1,
    row 2 1 4 4 1 0 1 1 2,
    row (-1) 1 4 4 2 2 0 1 1,
    row (-1) 1 4 4 2 2 2 1 1,
    row 1 1 4 4 2 4 2 1 3,
    row (-1) 1 4 6 2 2 2 1 1,
    row 1 1 4 6 2 2 4 1 1,
    row (-1) 1 4 6 4 4 4 2 1,
    row (-2) 1 5 4 1 0 1 1 0,
    row 4 1 5 4 1 0 1 1 1,
    row (-2) 1 5 4 1 0 1 1 2,
    row (-1) 1 6 6 2 2 2 1 1,
    row 1 1 6 6 2 2 4 1 1,
    row (-1) 1 6 6 2 4 4 1 3,
    row 1 1 6 6 3 3 3 2 2,
    row 1 1 6 6 3 5 3 1 2,
    row (-1) 1 6 6 4 2 2 1 1,
    row 2 1 6 6 4 4 2 1 1,
    row (-1) 1 6 6 4 4 4 2 1,
    row 1 1 6 6 4 6 4 2 3,
    row 2 1 6 8 1 1 3 2 2,
    row (-1) 1 6 8 1 3 3 2 2,
    row 1 1 6 8 2 2 2 1 1,
    row (-1) 1 8 6 2 4 4 1 3,
    row 1 1 8 6 4 6 4 2 3,
    row (-2) 1 8 8 1 1 3 2 2,
    row 1 1 8 8 1 3 3 2 2,
    row (-1) 1 8 8 2 2 2 1 1,
    row 2 1 8 8 2 4 4 2 3,
    row (-1) 1 8 8 2 6 4 2 3,
    row 1 1 8 8 3 5 3 1 2,
    row (-1) 1 8 8 4 6 4 2 3,
    row (-1) 1 8 10 3 3 3 2 2,
    row (-1) 1 8 10 3 3 5 2 2,
    row 1 1 8 10 4 4 4 2 1,
    row 1 1 10 8 3 3 3 2 2,
    row (-1) 1 10 8 4 6 4 2 3,
    row 1 1 10 10 3 3 3 2 2,
    row 1 1 10 10 3 3 5 2 2,
    row (-1) 1 10 10 4 6 4 2 3,
    row (-1) 1 10 10 4 6 6 2 3,
    row (-1) 2 8 10 3 3 3 2 2,
    row 1 2 8 10 4 4 2 2 1,
    row 1 2 8 10 4 4 4 2 1,
    row (-1) 2 8 12 3 1 3 2 0,
    row 1 2 8 12 4 4 4 2 1,
    row 1 2 10 10 3 3 3 2 2,
    row (-1) 2 10 10 4 6 4 2 3,
    row 1 2 10 12 3 1 3 2 0,
    row (-1) 2 10 12 4 4 4 2 1,
    row (-1) 2 10 12 4 4 6 2 1,
    row (-1) 2 10 12 5 5 5 3 2,
    row 1 2 10 12 6 4 4 2 1,
    row (-2) 2 10 12 6 6 4 2 1,
    row 1 2 10 12 6 6 6 3 1,
    row 1 2 12 12 4 6 6 2 3,
    row (-1) 2 12 12 6 8 6 3 3,
    row 1 2 12 14 5 5 5 3 2,
    row (-2) 2 14 14 5 5 5 3 2,
    row 2 2 14 14 6 8 6 3 3 ]

private abbrev L := Tree.endPt
private abbrev B := Tree.fork

private def plan : Tree :=
  (B 1 8
    (B 0 1
      (B 2 6
        (B 5 2
          (B 4 2
            (B 6 1
              (B 3 2 L (B 3 4 L (B 3 0 (B 7 1 L L) L)))
              (B 7 1
                (B 3 6 L (B 3 0 (B 6 0 L L) L))
                (B 7 3 (B 3 0 L (B 3 2 (B 6 0 L L) L)) L)))
            (B 4 4
              (B 6 1
                (B 3 0 L (B 7 2 (B 3 1 L (B 3 3 L L)) L))
                (B 6 3 (B 3 6 (B 7 1 L L) L) L))
              (B 6 2 (B 3 3 (B 4 6 L L) L) L)))
          (B 5 4
            (B 6 2
              (B 3 2
                (B 4 4 L (B 4 0 (B 7 1 L L) L))
                (B 3 3 (B 4 0 (B 7 1 L L) L) (B 3 4 L L)))
              (B 7 1 (B 4 5 (B 3 0 (B 6 0 L L) L) L) L))
            (B 7 1 (B 4 3 (B 6 0 (B 3 0 (B 5 0 L L) L) L) L) L)))
        (B 2 12
          (B 5 2
            (B 6 2
              (B 4 4 (B 3 0 L (B 3 4 (B 7 1 L L) L)) (B 3 0 (B 4 6 (B 7 1 L L) L) L))
              (B 4 5 (B 7 2 (B 3 0 (B 6 0 L L) L) L) (B 3 0 L L)))
            (B 5 4 (B 6 3 (B 3 2 (B 4 4 (B 7 1 L L) L) L) (B 4 4 L (B 7 1 L L))) L))
          (B 5 2 (B 2 0 (B 3 2 (B 7 3 (B 4 2 (B 6 0 L L) L) (B 6 0 L L)) L) L) L)))
      (B 2 12
        (B 5 2
          (B 3 0
            (B 4 2 (B 7 1 L (B 7 2 L L)) (B 6 3 (B 4 4 (B 7 2 L L) L) L))
            (B 3 6 (B 4 4 (B 7 1 (B 6 0 L L) (B 7 2 (B 6 0 L L) L)) L) L))
          (B 5 4 (B 3 4 (B 7 1 (B 4 6 (B 6 0 L L) L) L) (B 6 0 L (B 4 4 L L))) L))
        (B 5 2 (B 2 0 (B 4 2 (B 7 3 (B 3 0 (B 6 0 L L) L) L) L) L) L)))
    (B 7 1
      (B 0 1
        (B 5 2
          (B 4 4
            (B 3 4
              (B 6 1
                (B 1 6 (B 2 0 L (B 2 2 L L)) (B 1 0 (B 2 0 L L) L))
                (B 2 12 (B 1 4 L L) L))
              (B 3 3 (B 6 1 (B 1 10 (B 2 0 L L) L) L) L))
            (B 2 12 (B 1 6 (B 3 1 (B 4 2 (B 6 0 L L) L) L) L) (B 4 2 L L)))
          (B 4 3 (B 2 12 (B 1 10 (B 3 3 (B 5 0 (B 6 0 L L) L) L) L) L) (B 5 4 L L)))
        (B 4 4
          (B 5 4
            (B 3 6
              (B 6 1 (B 0 0 (B 1 0 (B 2 0 L L) L) L) L)
              (B 0 0
                (B 1 2
                  (B 2 0 (B 3 0 L (B 3 1 (B 6 0 L L) L)) (B 2 2 (B 3 0 L L) L))
                  (B 3 4 L L))
                L))
            (B 1 0 L L))
          (B 0 0 (B 5 2 (B 6 0 L L) L) L)))
      (B 7 2
        (B 5 2
          (B 0 1
            (B 6 2
              (B 4 3 (B 3 3 (B 2 8 (B 1 2 L L) L) (B 2 0 L L)) (B 2 12 (B 4 4 L L) L))
              (B 1 2 (B 2 0 (B 6 1 (B 3 0 L L) L) L) L))
            (B 1 2 (B 2 0 (B 6 1 (B 4 3 L L) L) L) L))
          L)
        (B 0 0 (B 5 2 (B 1 2 (B 2 0 (B 3 0 (B 4 0 L (B 4 2 L L)) L) L) L) L) L))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- Check the full tree and all integer payments by kernel reduction.
/-- Positivity on the whole closed translated orthant. -/
theorem valid : Valid 8 terms :=
  sound (t := plan) (by decide +kernel)

end SPR.N8.Back.Low
