import SPR.N9.Ratio.Log

/-!
# Propagation of a strict decrease for the quotient of two quadratics
-/

namespace SPR.N9.DoubleFour

noncomputable section


open Ratio

/-- After the affine factor has been charged at c,d, the quotient is strictly
decreasing on any later chord. Only positivity of the two readings and the sign
of the leading coefficients are used. -/
private theorem propagate {k e c d f y z t : ℝ} (hk : 0 ≤ k)
    (hc : c < d) (hd : d < f) (ht : 0 < (k * d + e) * (y - d))
    (hz : 0 < (z - d) * (t - d))
    (h : (k * d + e) * (y - d) * ((z - c) * (t - c)) <
      (k * c + e) * (y - c) * ((z - d) * (t - d))) :
    (k * f + e) * (y - f) * ((z - d) * (t - d)) < (k * d + e) * (y - d) * ((z - f) * (t - f)) := by
  have h₁ := mul_lt_mul_of_pos_left h (sub_pos.mpr hd)
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr hc).le
    (sub_pos.mpr hd).le) (sub_pos.mpr (hc.trans hd)).le) (add_nonneg (mul_nonneg hk hz.le) ht.le)
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hc)).mp
  linarith only [h₁,h₂]

private theorem back (x y t : ℝ) : changeLog (t - x) (t - y) = step x y t := by
  rw [step,← neg_sub t x,← neg_sub t y,change_neg]

theorem transfer {k e c d f g y z t : ℝ} (hk : 0 ≤ k) (he : 0 < e)
    (hp : 0 < c) (h₁ : c < d) (h₂ : d < f) (h₃ : f < g) (h₄ : g < y)
    (h₅ : y < z) (h₆ : y < t)
    (h : changeLog (k * c + e) (k * d + e) + step c d y < step c d z + step c d t) :
    changeLog (k * f + e) (k * g + e) + step f g y < step f g z + step f g t := by
  let A := fun x ↦ (k * x + e) * (y - x)
  let B := fun x ↦ (z - x) * (t - x)
  have pp (x : ℝ) (hx : 0 < x) := add_pos_of_nonneg_of_pos (mul_nonneg hk hx.le) he
  have pa (x : ℝ) (hx : 0 < x) (hy : x < y) : 0 < A x :=
    mul_pos (pp _ hx) (sub_pos.mpr hy)
  have pb (x : ℝ) (hy : x < y) : 0 < B x :=
    mul_pos (sub_pos.mpr (hy.trans h₅)) (sub_pos.mpr (hy.trans h₆))
  have rule {x v : ℝ} (hx : 0 < x) (hv : x < v) (hv' : v < y) :
      changeLog (k * x + e) (k * v + e) + step x v y < step x v z + step x v t ↔
        A v * B x < A x * B v := by
    have hx' := hv.trans hv'
    rw [← back x v y,← back x v z,← back x v t,
      ← change_mul (pp _ hx).ne' (pp _ (hx.trans hv)).ne'
        (sub_pos.mpr hx').ne' (sub_pos.mpr hv').ne',
      ← change_mul (sub_pos.mpr (hx'.trans h₅)).ne' (sub_pos.mpr (hv'.trans h₅)).ne'
        (sub_pos.mpr (hx'.trans h₆)).ne' (sub_pos.mpr (hv'.trans h₆)).ne']
    change changeLog (A x) (A v) < changeLog (B x) (B v) ↔ _
    have ax := pa _ hx hx'
    have av := pa _ (hx.trans hv) hv'
    have bx := pb _ hx'
    have bv := pb _ hv'
    rw [← Real.log_lt_log_iff (mul_pos av bx) (mul_pos ax bv),Real.log_mul av.ne' bx.ne',
      Real.log_mul ax.ne' bv.ne',changeLog,changeLog]
    constructor <;> intro hh <;> linarith only [hh]
  have dy := h₂.trans (h₃.trans h₄)
  have df := hp.trans h₁
  have hm := propagate hk h₁ h₂ (pa _ df dy) (pb _ dy) ((rule hp h₁ dy).mp h)
  exact (rule (df.trans h₂) h₃ h₄).mpr
    (propagate hk h₂ h₃ (pa _ (df.trans h₂) (h₃.trans h₄)) (pb _ (h₃.trans h₄)) hm)

end
end SPR.N9.DoubleFour


