import SPR.N9.LastHermite.Jet

/-!
# Eliminating all five coefficients from two Hermite contacts

The product has zero third difference. A strictly negative third
difference of its first factor therefore forces that factor to
rise faster than a line through b, provided its first tangent supports.
-/
namespace SPR.N9.LastHermite
noncomputable section
variable {p q b H K A B U V C D : ℝ}

theorem rule (h : Budget p q b H K A B) (hp : b < p) (hq : p < q)
    (hu : 0 < U) (hk : 0 < K)
    (e : defect (q - p) (U * H) (C * H + U * A) (V * K) (D * K + V * B) = 0)
    (hc : defect (q - p) U C V D < 0) (hs : 0 ≤ V - U - (q - p) * C) :
    U < (p - b) * C := by
  by_contra! he
  have h₀ := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hp) hk) hc
  have h₁ := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hq.le)) h.slope) hs
  have h₂ := mul_le_mul_of_nonneg_left he
    (mul_nonneg (sub_nonneg.mpr hq.le) h.support)
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hu.le h.third
  unfold defect at *
  suffices (0 : ℝ) < 0 from (lt_irrefl _ this)
  linear_combination h₀ + h₁ + h₂ + h₃ - (p - b) * e

/-- The residual of the rational cubic divided by a double pole. -/
def body (a u v t : ℝ) := t + a + u / t - v / t ^ 2

def rate (u v t : ℝ) := 1 - u / t ^ 2 + 2 * v / t ^ 3

theorem split {a u v : ℝ} (hp : 0 < p) (hq : p < q) (hv : 0 < v)
    (hu : 2 * v * (1 / p + 1 / q) < u) :
    defect (q - p) (body a u v p) (rate u v p) (body a u v q) (rate u v q) < 0 ∧
    0 ≤ body a u v q - body a u v p - (q - p) * rate u v p := by
  have ht := hp.trans hq
  have hd := sub_pos.mpr hq
  constructor
  · have e : defect (q - p) (body a u v p) (rate u v p) (body a u v q) (rate u v q) =
        (q - p) ^ 3 / (p ^ 2 * q ^ 2) * (2 * v * (1 / p + 1 / q) - u) := by
      unfold defect body rate
      field_simp
      ring
    rw [e]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hu)
  · have e : body a u v q - body a u v p - (q - p) * rate u v p =
        (q - p) ^ 2 / (p ^ 2 * q) * (u - 2 * v * (1 / p + 1 / q) + v / q) := by
      unfold body rate
      field_simp
      ring
    rw [e]
    exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr hu.le) (div_pos hv ht).le)

end
end SPR.N9.LastHermite
