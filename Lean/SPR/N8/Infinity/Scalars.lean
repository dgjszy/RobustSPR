import SPR.N8.Infinity.ExactPrices

/-!
# Four scalar coordinates and the retained contact product

Use u = Y Z / (A P) itself. Its lower bound will follow from the two
factorizations of the common volume. This keeps the exact quadratic
coefficient in the left window without another relaxation.
-/

namespace SPR.N8.Infinity.Chart

noncomputable section

variable (c : Chart)

/-- Left true root relative to the first middle pole. -/
def α := c.A / c.P

/-- Actual product of the two normalized left contacts divided by α. -/
def contact := (c.Y*c.Z) / (c.A*c.P)

/-- Ratio of the two middle pole coordinates. -/
def k := c.P / c.Q

/-- Right inner position measured in units of the second pole. -/
def h := c.H / c.Q

/-- Right outer contact in the same units. -/
def f := c.F / c.Q

/-- Right true root in the same units. -/
def r := c.R / c.Q

/-- Effective right scale. -/
def w := Real.sqrt (c.h^2 * c.f / c.r)

/-- Scaled bound on both of the far factors. -/
def cap := c.contact * c.w^2

/-- The intermediate right scale used to eliminate r. -/
def B := c.h^2 / c.r

theorem α_pos : 0 < c.α := div_pos c.ap c.pp
theorem α_lt : c.α < 1 := (div_lt_one c.pp).mpr (c.az.trans c.zp)

theorem contact_pos : 0 < c.contact :=
  div_pos (mul_pos c.yp c.zpos) (mul_pos c.ap c.pp)

theorem contact_lt : c.contact < 1 :=
  (div_lt_one (mul_pos c.ap c.pp)).mpr (mul_lt_mul c.ya c.zp.le c.zpos c.ap.le)

theorem k_pos : 0 < c.k := div_pos c.pp c.qp
theorem h_pos : 0 < c.h := div_pos c.hp c.qp
theorem f_pos : 0 < c.f := div_pos c.fp c.qp
theorem r_pos : 0 < c.r := div_pos c.rp c.qp

theorem h_lt : c.h < c.r := (div_lt_div_iff_of_pos_right c.qp).mpr c.rh
theorem r_lt : c.r < c.f := (div_lt_div_iff_of_pos_right c.qp).mpr c.fr
theorem f_lt : c.f < 1 := (div_lt_one c.qp).mpr c.qf
theorem r_one : c.r < 1 := c.r_lt.trans c.f_lt

theorem w_pos : 0 < c.w :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (sq_pos_of_pos c.h_pos) c.f_pos) c.r_pos)

theorem B_pos : 0 < c.B := div_pos (sq_pos_of_pos c.h_pos) c.r_pos

theorem w_sq : c.w ^ 2 = c.h ^ 2 * c.f / c.r :=
  Real.sq_sqrt (div_pos (mul_pos (sq_pos_of_pos c.h_pos) c.f_pos) c.r_pos).le

theorem w_B : c.w ^ 2 = c.B * c.f := by rw [c.w_sq,B,div_mul_eq_mul_div]

theorem B_h : c.B < c.h := by
  rw [B,div_lt_iff₀ c.r_pos,pow_two]
  exact mul_lt_mul_of_pos_left c.h_lt c.h_pos

theorem w_lower : c.h < c.w := by
  apply lt_of_pow_lt_pow_left₀ 2 c.w_pos.le
  rw [c.w_sq,lt_div_iff₀ c.r_pos]
  exact mul_lt_mul_of_pos_left c.r_lt (sq_pos_of_pos c.h_pos)

theorem w_product : c.w ^ 2 < c.h * c.f := by
  rw [c.w_B]
  exact mul_lt_mul_of_pos_right c.B_h c.f_pos

theorem w_upper : c.w < c.f := by
  apply lt_of_pow_lt_pow_left₀ 2 c.f_pos.le
  rw [pow_two c.f]
  exact c.w_product.trans (mul_lt_mul_of_pos_right (c.h_lt.trans c.r_lt) c.f_pos)

theorem w_one : c.w < 1 := c.w_upper.trans c.f_lt

theorem B_lower : c.w ^ 2 < c.B := by
  rw [c.w_B]
  exact mul_lt_of_lt_one_right c.B_pos c.f_lt

theorem w_r : c.w ^ 2 < c.r := c.B_lower.trans (c.B_h.trans c.h_lt)

theorem cap_pos : 0 < c.cap := mul_pos c.contact_pos (sq_pos_of_pos c.w_pos)
theorem cap_upper : c.cap < c.w ^ 2 := mul_lt_of_lt_one_left (sq_pos_of_pos c.w_pos) c.contact_lt
theorem cap_one : c.cap < 1 := c.cap_upper.trans (c.w_r.trans c.r_one)

theorem AP : c.α * c.P = c.A := div_mul_cancel₀ _ c.pp.ne'
theorem product : c.contact * (c.A * c.P) = c.Y * c.Z :=
  div_mul_cancel₀ _ (mul_pos c.ap c.pp).ne'
theorem PQ : c.k * c.Q = c.P := div_mul_cancel₀ _ c.qp.ne'
theorem HQ : c.h * c.Q = c.H := div_mul_cancel₀ _ c.qp.ne'
theorem FQ : c.f * c.Q = c.F := div_mul_cancel₀ _ c.qp.ne'
theorem RQ : c.r * c.Q = c.R := div_mul_cancel₀ _ c.qp.ne'

theorem weight_eq : c.cap * c.Q * (c.Q * c.R) = c.contact * c.H ^ 2 * c.F := by
  have hq := c.qp
  have hr := c.rp
  rw [cap,c.w_sq,h,f,r]
  field_simp

/-- Exact product makes the affine comparison reduce to a difference of sums. -/
theorem left_sum {t : ℝ} (ht : 0 ≤ t) :
    (c.P - c.Y * t) * (c.P - c.Z * t) ≤ (c.P - c.A * t) * (c.P - c.contact * c.P * t) := by
  have he : c.A * (c.contact*c.P) = c.Y*c.Z := by rw [← c.product]; ring
  have hh : c.A+c.contact*c.P ≤ c.Y+c.Z := by
    apply le_of_mul_le_mul_left _ c.ap
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr c.ya.le) (sub_nonneg.mpr c.az.le)]
  nlinarith only [congrArg (fun a : ℝ ↦ a*t^2) he,
    mul_le_mul_of_nonneg_right hh (mul_nonneg c.pp.le ht)]

end
end SPR.N8.Infinity.Chart
