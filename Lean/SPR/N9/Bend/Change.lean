import SPR.N9.Bend.Layout

/-!
# Factorwise change of variables at the physical second contact
-/

namespace SPR.N9.Bend

noncomputable section


namespace Layout

variable (T : Layout)


def sq (t : ℝ) := (T.k * t + T.w) * ((t - T.u) * (t - T.v) * (t - T.m) * (t - T.q)) ^ 2
def xx (t : ℝ) := (t - T.r) * (t - T.s) * (T.h - t) * (T.l - t)
def cc (t : ℝ) := (t - T.c) * (T.d - t) * (T.j - t) * (t - T.z)

theorem sq_pos : 0 < T.sq T.b :=
  mul_pos T.base (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr T.bu.ne) (sub_ne_zero.mpr T.bv.ne)) (sub_ne_zero.mpr T.bm.ne))
    (sub_ne_zero.mpr T.bq.ne)))

theorem xx_neg : 0 < -T.xx T.b := by
  unfold xx
  rw [← neg_mul,← neg_mul,← mul_neg,neg_sub]
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr T.rb) (sub_pos.mpr T.bs))
    (sub_pos.mpr T.bh)) (sub_pos.mpr T.bl)

theorem cc_pos : 0 < T.cc T.b := by
  unfold cc
  rw [← neg_sub T.c,← neg_sub T.z,neg_mul,neg_mul,neg_mul_neg]
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr T.bc) (sub_pos.mpr T.bd))
    (sub_pos.mpr T.bj)) (sub_pos.mpr T.bz)

theorem at_zero : T.coord 0 = T.b := by simp [coord]
theorem at_y : T.coord T.shape.y = T.a := by
  change T.b - T.g * ((T.b - T.a) / T.g) = T.a
  rw [mul_div_cancel₀ _ T.gp.ne',sub_sub_cancel]
theorem other_pos : 0 < T.coord (-T.shape.x) := by
  unfold coord
  rw [mul_neg,sub_neg_eq_add]
  exact add_pos T.bp (mul_pos T.gp T.shape.xp)

theorem scale (t : ℝ) : T.coord t = T.b * (1 - T.shape.n * t) := by
  change T.b - T.g * t = T.b * (1 - T.g / T.b * t)
  rw [mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ T.bp.ne']

theorem left (t : ℝ) : T.coord t - T.r = (T.b - T.r) * (1 - T.shape.p * t) := by
  change T.b - T.g * t - T.r = (T.b - T.r) * (1 - T.g / (T.b - T.r) * t)
  rw [mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr T.rb).ne']
  ring

theorem high {u : ℝ} (h : T.b < u) (t : ℝ) :
    u - T.coord t = (u - T.b) * (1 + T.R u * t) := by
  unfold R coord
  rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr h).ne']
  ring

theorem right {u : ℝ} (h : T.b < u) (t : ℝ) :
    T.coord t - u = (T.b - u) * (1 + T.R u * t) := by
  rw [← neg_sub u, T.high h,← neg_mul,neg_sub]

theorem remainder (t : ℝ) :
    T.k * T.coord t + T.w = (T.k * T.b + T.w) * (1 - T.shape.τ * t) := by
  change T.k * (T.b - T.g * t) + T.w = (T.k * T.b + T.w) * (1 - T.g * T.k / (T.k * T.b + T.w) * t)
  rw [mul_sub (T.k * T.b + T.w),mul_one,← mul_assoc,mul_div_cancel₀ _ T.base.ne']
  ring

theorem square (t : ℝ) : T.sq (T.coord t) = T.sq T.b * T.shape.A t := by
  unfold sq Shape.A
  rw [T.remainder,T.right T.bu,T.right T.bv,T.right T.bm,T.right T.bq,T.unit,one_mul]
  change _ = _ * ((1 - T.shape.τ * t) * ((1 + t) * (1 + T.R T.v * t) *
    (1 + T.R T.m * t) * (1 + T.R T.q * t)) ^ 2)
  simp only [mul_pow]
  ac_rfl

theorem even (i : ℕ) (t : ℝ) :
    T.xx (T.coord t) * T.coord t ^ i = T.xx T.b * T.b ^ i * T.shape.E i t := by
  unfold xx Shape.E Shape.B
  rw [T.left,T.right T.bs,T.high T.bh,T.high T.bl,T.scale,mul_pow]
  change _ = _ * ((1 - T.shape.p * t) * (1 + T.R T.s * t) *
    ((1 + T.R T.h * t) * (1 + T.R T.l * t)) * (1 - T.shape.n * t) ^ i)
  ac_rfl

theorem odd (i : ℕ) (t : ℝ) :
    T.coord t * T.cc (T.coord t) * T.coord t ^ i = T.b * T.cc T.b * T.b ^ i * T.shape.F i t := by
  unfold cc Shape.F Shape.W Shape.Y
  rw [T.right T.bc,T.high T.bd,T.high T.bj,T.right T.bz,T.scale,mul_pow]
  change _ = _ * ((1 - T.shape.n * t) *
    ((1 + T.R T.d * t) * (1 + T.R T.j * t) * (1 + T.R T.z * t)) *
    (1 + T.R T.c * t) * (1 - T.shape.n * t) ^ i)
  ac_rfl

end Layout

end
end SPR.N9.Bend

