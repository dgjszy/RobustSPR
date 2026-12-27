import SPR.N8.Infinity.Scalars

/-!
# Algebraic elimination of the intermediate right root

Cross multiplication reduces the two monotonicity statements to
products of ordered distances. In the left window the remaining
fraction is convex in B. A signed slope comparison suffices to select
an endpoint, avoiding differentiation.
-/

namespace SPR.N8.Infinity

open Set

noncomputable section

namespace Chart

variable (c : Chart) {t : ℝ}

/-- Moving r down to B increases the left majorant. -/
theorem left_move (ht : t ∈ Ico (0 : ℝ) 1) :
    (c.k + c.h * t) ^ 2 * (c.k + c.B) ≤ (c.k + c.B * t) ^ 2 * (c.k + c.r) := by
  have hp := c.r_pos
  have hh := c.h_pos
  have hk := c.k_pos
  have h₀ := ht.1
  have h₁ := sub_pos.mpr ht.2
  have hd := sub_pos.mpr c.h_lt
  apply sub_nonneg.mp
  have he : (c.k+c.B*t)^2*(c.k+c.r)-(c.k+c.h*t)^2*(c.k+c.B) =
      c.k*(c.r-c.h)*(c.h^2*t*((c.r-c.h)*t+2*c.r*(1-t)) +
        c.k*c.r*((c.r-c.h)+2*c.h*(1-t))) / c.r^2 := by
    rw [B]
    field_simp
    ring
  rw [he]
  positivity

/-- Moving r up to f increases the right majorant. -/
theorem right_move (ht : t ∈ Ico (0 : ℝ) 1) :
    (1 - c.h * t) ^ 2 * (1 - c.f) ≤ (1 - c.w * t) ^ 2 * (1 - c.r) := by
  have hh := c.h_pos
  have h₀ := ht.1
  have hd := sub_pos.mpr c.w_lower
  have hx := mul_lt_of_lt_one_right hh ht.2
  have h₁ := sub_pos.mpr (hx.trans c.h_lt)
  have h₂ := sub_pos.mpr ((mul_lt_of_lt_one_right c.w_pos ht.2).trans c.w_one)
  have hy := mul_nonneg hh.le h₀
  have hs : 0 < c.r-(c.h*t)^2 := by
    apply sub_pos.mpr
    rw [pow_two]
    exact (mul_le_of_le_one_right hy ((hx.trans c.h_lt).trans c.r_one).le).trans_lt
      (hx.trans c.h_lt)
  have he : c.h^2 * ((1-c.w*t)^2*(1-c.r)-(1-c.h*t)^2*(1-c.f)) =
      (c.w-c.h)*((c.w-c.h)*(c.r-(c.h*t)^2)+2*c.h*(c.r-c.h*t)*(1-c.w*t)) := by
    have h := (eq_div_iff c.r_pos.ne').mp c.w_sq
    linear_combination -(1-c.h*t)^2 * h
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hh)
  rw [he]
  positivity

/-- Geometric mean bound for the right window without moving r. -/
theorem right_pair (ht : t ∈ Ico (0 : ℝ) 1) :
    (1 - c.f * t) * (1 - c.h * t) ≤ (1 - c.w * t) ^ 2 := by
  have hs : 0 ≤ c.f+c.h-2*c.w := by
    have hp := c.f_pos
    have hh := c.h_pos
    have hw := c.w_pos
    nlinarith only [c.w_product,sq_nonneg (c.f-c.h),hp,hh,hw]
  have he : 0 ≤ c.f*c.h-c.w^2 := by rw [mul_comm]; exact sub_nonneg.mpr c.w_product.le
  have ha : 0 ≤ (1-c.f)*(1-c.h) := mul_nonneg (sub_pos.mpr c.f_lt).le
    (sub_pos.mpr (c.h_lt.trans c.r_one)).le
  have hz : c.f+c.h-2*c.w ≥ c.f*c.h-c.w^2 := by
    have h₁ := sub_pos.mpr c.f_lt
    have h₂ := sub_pos.mpr (c.h_lt.trans c.r_one)
    have h₃ := sub_pos.mpr c.w_one
    nlinarith only [hs,h₁,h₂,h₃,sq_nonneg (c.f-c.h),c.w_product,
      mul_nonneg hs (add_nonneg h₁.le h₂.le)]
  nlinarith only [mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right he ht.2.le).trans hz) ht.1]

end Chart

/-- The difference of two candidate values has the sign of a single slope. -/
def slope (k t a b : ℝ) :=
  a * k * t ^ 2 + a * t ^ 2 * b + (2 * t - 1) * k ^ 2 + k * t ^ 2 * b

theorem slope_eq (k t a b : ℝ) :
    (k + b * t) ^ 2 * (k + a) - (k + a * t) ^ 2 * (k + b) = (b - a) * slope k t a b := by
  unfold slope
  ring

theorem slope_mono {k t a b c : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    slope k t a b ≤ slope k t b c := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  unfold slope
  gcongr

end
end SPR.N8.Infinity
