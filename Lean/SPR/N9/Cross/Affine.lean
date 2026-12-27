import SPR.N9.Cross.Cost

/-!
# The affine lower bound in a-r and the unused distance budget
-/

namespace SPR.N9.Cross

noncomputable section

/-- The homography relating left and right inverse distances. -/
def f (n z : ℝ) := n * (z - 1) / (n + z)

/-- The cost without the centre charge and the reciprocal potential. -/
def base (n s t a b B p m g h : ℝ) :=
  236 * b ^ 2 + (1120 * (a + g) - 2800) * b -
    (425 * a ^ 2 + 600 * a * g + 400 * s ^ 2 + 100 * n * (B - 1))-
    4480 * (s - t) - 800 * p ^ 2 + B * (1120 * n - 1680 + 420 * B - 1120 * (p + h) - 2240 * m)

/-- Pairing from the opposite direction will cancel the potential. -/
def bill (n s t a b B p m q g h Z : ℝ) :=
  base n s t a b B p m g h + 1120 * b * Z - 6720 * (1 - q) / (1 + q)

namespace Cost

set_option maxHeartbeats 2000000 in
-- The only expansion is homogeneous of degrees two in the rescaled quantities.
theorem rescale (y d q n s t a b B p m g h U V D : ℝ) :
    core y q d (n * d) (s * d) (t * d) (a * y * d) (b * y * d) (B * y * d) (g * y * d)
        (p * d * U) (m * d * V) (h * d * U) U V D =
      (y * d) ^ 2 * U ^ 2 * V*
        ((base n s t a b B p m g h * (1 + q) - 6720 * (1 - q)) * D+
          1120 * (1 + q) * b * ((n + t) * (1 + t) * d * U)) := by
  simp only [core,N,Nat.cast_ofNat,Nat.cast_one,base]
  ring

theorem earn {y d q n s t a b B p m g h U V D Z : ℝ}
    (hy : 0 < y) (hd : 0 < d) (hq : 0 < q) (hu : 0 < U) (hv : 0 < V)
    (hD : 0 < D) (hz : Z * D = (n + t) * (1 + t) * d * U)
    (hc : 0 ≤ core y q d (n * d) (s * d) (t * d) (a * y * d) (b * y * d) (B * y * d) (g * y * d)
        (p * d * U) (m * d * V) (h * d * U) U V D) :
    0 ≤ bill n s t a b B p m q g h Z := by
  rw [rescale,← hz] at hc
  have he := nonneg_of_mul_nonneg_right hc (by positivity)
  unfold bill
  rw [sub_nonneg,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hD
  linarith only [he]

end Cost
end
end SPR.N9.Cross

