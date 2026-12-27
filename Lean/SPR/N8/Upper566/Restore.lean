import SPR.N8.Upper566.Scale
import SPR.N8.Corridor566.Scene

/-!
# The physical coordinate and the normalizing factor in each axis
-/

namespace SPR.N8.Upper566

noncomputable section

open Corridor566

namespace Reading

variable (R : Reading)

def back (t : ℝ) := R.τ + R.unit*t

theorem back_pos {t : ℝ} (ht : 0 ≤ t) : 0 < R.back t :=
  add_pos_of_pos_of_nonneg R.tp (mul_nonneg R.unit_pos.le ht)

theorem back_lt {t s : ℝ} (h : t < s) : R.back t < R.back s :=
  add_lt_add_right (mul_lt_mul_of_pos_left h R.unit_pos) _

theorem back_eq (z : ℝ) : R.back (R.at' z) = z := by
  rw [back, at', mul_div_cancel₀ _ R.unit_pos.ne', add_sub_cancel]

theorem back_one : R.back 1 = R.w := by simp [back, unit]
theorem back_zero : R.back 0 = R.τ := by simp [back]

theorem diff (a t : ℝ) : a - R.back t = R.unit*(R.at' a - t) := by
  rw [back, mul_sub, at', mul_div_cancel₀ _ R.unit_pos.ne']
  ring

theorem step (a t : ℝ) : R.back t - a = R.unit*(t - R.at' a) := by
  rw [← neg_sub, R.diff]
  ring

def residual (t : ℝ) := R.L.val (R.back t) / R.unit^2

namespace Valid

variable {R : Reading} (V : R.Valid)

include V

def scene : Scene :=
  ⟨V.order, R.g/R.unit, R.G/R.unit, R.residual,
    div_pos R.gp R.unit_pos, div_pos R.Gp R.unit_pos⟩

theorem back_time (t : ℝ) : R.back t = R.unit*(V.scene.τ+t) := by
  change _ = R.unit*(R.τ/R.unit+t)
  rw [mul_add, mul_div_cancel₀ _ R.unit_pos.ne', back]

theorem initialDiff (t : ℝ) : R.α - R.back t = R.unit*(-(V.scene.α+t)) := by
  change _ = R.unit*(-((R.τ-R.α)/R.unit+t))
  rw [mul_neg, mul_add, mul_div_cancel₀ _ R.unit_pos.ne', back]
  ring

theorem lo_eq (t : ℝ) : R.lo (R.back t) = R.unit^4 * V.scene.f t := by
  rw [Frame.lo, Lower44.quartic, V.initialDiff, R.diff, R.diff, R.diff]
  unfold Scene.f
  change _ = R.unit^4 * (-(V.scene.α+t)*(R.at' R.i-t)*(R.at' R.k-t)*(R.at' R.n-t))
  ring

theorem T_eq (t : ℝ) : R.T (R.back t) = R.unit^4 * V.scene.T t := by
  rw [Frame.T, Lower44.cubic, R.diff, R.diff, R.diff, V.back_time]
  change _ = R.unit^4 * ((V.scene.τ+t)*((R.at' R.c-t)*(R.at' R.d-t)*(R.at' R.j-t)))
  ring

end Valid
end Reading

end
end SPR.N8.Upper566
