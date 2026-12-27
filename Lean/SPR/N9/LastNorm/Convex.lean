import SPR.N9.RootMean.Physical

/-!
# Three samples on the very same residual quadratic

The lower norm on the right is paid for by its actual value at l.
The argument is valid even when the radius vanishes at one point.
-/
namespace SPR.N9.LastNorm
noncomputable section
open Real SPR.N8

variable {N : Twin.Pair}

theorem value_nonneg (hm : 0 ≤ N.m) (t : ℝ) : 0 ≤ N.val t :=
  (sq_nonneg _).trans (N.lower hm _)

theorem distance (hm : 0 ≤ N.m) {a b : ℝ} (hab : a ≤ b) :
    √(N.val a) ≤ √(N.val b) + (b - a) := by
  have hv : N.val a = N.val b + 2 * (b - a) * (N.m - b) + (b - a)^2 := by
    unfold Twin.Pair.val Twin.quad
    ring
  have hs : N.m - b ≤ √(N.val b) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (value_nonneg hm b),← neg_sub b N.m,neg_sq]
    exact N.lower hm b
  apply le_of_sq_le_sq _ (add_nonneg (sqrt_nonneg _) (sub_nonneg.mpr hab))
  rw [sq_sqrt (value_nonneg hm a),hv,add_sq,sq_sqrt (value_nonneg hm b)]
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab)]

/-- Convexity gives a lower estimate at the fourth root. -/
theorem outer (hm : 0 ≤ N.m) {r s l : ℝ} (hr : r < s) (hl : s < l) :
    (l - s) * √(N.val r) ≤ (l - r) * √(N.val s) + (s - r) * √(N.val l) := by
  have ht := distance hm hr.le
  have hv : (√(N.val r) - √(N.val s))^2 ≤ (s - r)^2 := by
    have ha := value_nonneg hm r
    have hb := value_nonneg hm s
    have hx : √(N.val s) ≤ √(N.val r) + (s - r) := by
      apply le_of_sq_le_sq _ (add_nonneg (sqrt_nonneg _) (sub_pos.mpr hr).le)
      rw [sq_sqrt hb,add_sq,sq_sqrt ha]
      have he : r - N.m ≤ √(N.val r) := by
        apply le_of_sq_le_sq _ (sqrt_nonneg _)
        rw [sq_sqrt ha]
        exact N.lower hm r
      have hz : N.val s = N.val r + 2 * (s - r) * (r - N.m) + (s - r)^2 := by
        unfold Twin.Pair.val Twin.quad
        ring
      linarith only [hz,mul_le_mul_of_nonneg_left he (sub_pos.mpr hr).le]
    rw [sq_le_sq,abs_of_pos (sub_pos.mpr hr)]
    exact abs_le.mpr ⟨by linarith only [hx],by linarith only [ht]⟩
  rw [← sub_le_iff_le_add']
  apply le_of_sq_le_sq _ (mul_nonneg (sub_pos.mpr hr).le (sqrt_nonneg _))
  have he : (s-r)^2 * N.val l - ((l-s)*√(N.val r) - (l-r)*√(N.val s))^2 =
      (l-s)*(l-r)*((s-r)^2 - (√(N.val r) - √(N.val s))^2) := by
    rw [sub_sq ((l-s)*√(N.val r)), mul_pow, mul_pow, sub_sq (√(N.val r)),
      sq_sqrt (value_nonneg hm r),
      sq_sqrt (value_nonneg hm s)]
    unfold Twin.Pair.val Twin.quad
    ring
  rw [mul_pow,sq_sqrt (value_nonneg hm l)]
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg
    (mul_pos (sub_pos.mpr hl) (sub_pos.mpr (hr.trans hl))).le (sub_nonneg.mpr hv))

end
end SPR.N9.LastNorm
