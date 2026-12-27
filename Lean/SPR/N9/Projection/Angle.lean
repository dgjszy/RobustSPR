import SPR.N9.Projection.Curve
import SPR.N9.Jump.Close

/-!
# The finite slope is a rescaled value of the same curve
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Projection
variable (P : Data)

def s := Real.sqrt P.Y
def scale := P.s / P.ρ
def proj (d : ℝ) := curve P.h P.s (d ^ 2 * P.b) d

theorem sp : 0 < P.s := Real.sqrt_pos.2 P.Yp
theorem ss : P.s ^ 2 = P.Y := Real.sq_sqrt P.Yp.le
theorem scp : 0 < P.scale := div_pos P.sp P.rhop
theorem sc_eq : P.scale * P.ρ = P.s := div_mul_cancel₀ _ P.rhop.ne'
theorem sc_sq : P.h * P.scale ^ 2 = P.t := by
  rw [scale,div_pow,P.ss,P.gain_eq]
  have hh := P.hp
  have hr := P.rhop
  field_simp
theorem sc1 : P.scale < 1 := by
  have h := P.sc_sq.trans_lt P.th
  have he : P.scale ^ 2 < 1 := lt_of_mul_lt_mul_left (by rwa [mul_one]) P.hp.le
  nlinarith only [sq_nonneg (P.scale - 1),he]

theorem angular_eq {m : ℝ} (w : P.Range m) :
    P.angular m = curve P.t P.ρ (m ^ 2 * P.b) m := by
  have hi := single P.bp P.b1 w.sq1
  rw [angular,curve,mul_comm P.t P.ρ,mul_right_comm P.ρ P.t m,mul_comm P.ρ m,
    ← div_div]
  congr 1
  rw [div_eq_iff hi.ne',sub_mul,div_mul_cancel₀ _ hi.ne']
  ring

theorem scale_eq {m : ℝ} (w : P.Range m) :
    curve P.h P.s (m ^ 2 * P.b) (P.scale * m) * P.h = P.angular m * P.t := by
  rw [P.angular_eq w,curve,curve,← P.sc_sq,← P.sc_eq]
  rw [mul_pow,show P.h * (P.scale * P.ρ) * (P.scale * m) =
    P.h * P.scale ^ 2 * P.ρ * m by ring,
    ← mul_sub P.scale, mul_pow, mul_pow]
  ring
end
end SPR.N9.Plane.Data
