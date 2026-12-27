import SPR.N9.SingleScale.Joint

/-!
# The last even root with both true odd distances retained
-/
noncomputable section
namespace SPR.N9.SingleScale

namespace Layout

variable (t : Layout)
def due := Real.sqrt (1 - t.η) * (t.X * (1 - t.X))

theorem due_pos : 0 < t.due :=
  mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr t.ew)) (mul_pos t.Xp (sub_pos.mpr t.X1))

theorem due_sq :
    t.due^2 = (1 - t.η) * ((t.x - 1) / t.x^2)^2 := by
  have hx := t.xp
  rw [due, mul_pow,Real.sq_sqrt (sub_pos.mpr t.ew).le, X]
  congr 2
  field_simp

theorem z_minus : 1 - t.Z = t.x / t.δ := by
  have hp := t.δp
  unfold Z
  field_simp
  ring

theorem zm_ratio : t.Z - t.M = t.x * (t.δ - t.ν) / (t.ν * t.δ) := by
  have hp := t.δp
  have hn := t.np
  unfold M Z
  field_simp
  ring

namespace Outer
variable {t} (h : t.Outer)
include h

theorem weighted :
    (1 - t.η) * (t.x - 1)^2 * t.ν < t.δ^2 * (t.δ - t.x) * (t.δ - t.ν) * t.x := by
  have hb := t.xw.trans t.xb
  have he := mul_pos (sub_pos.mpr t.ew) (sub_pos.mpr hb)
  have hs := sub_pos.mpr t.xw
  have ha : (1 - t.η) * (t.x - 1) ≤ (1 - t.η) * (t.β - 1) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right t.xb.le _) (sub_pos.mpr t.ew).le
  have hn : (t.x - 1) * t.ν < (t.ν - 1) * t.x := by linarith only [t.xn]
  have hh := (mul_lt_mul_of_pos_right h.width t.xp)
  have hu := mul_lt_mul_of_pos_right
    (mul_lt_mul (sub_lt_self t.δ t.ep) (sub_le_sub_left t.xb.le t.δ)
      (sub_pos.mpr (t.bn.trans t.nd)) t.δp.le)
    (mul_pos (mul_pos t.δp (sub_pos.mpr t.nd)) t.xp)
  linarith only [mul_le_mul_of_nonneg_right ha (mul_pos hs t.np).le,mul_lt_mul_of_pos_left hn he,hh,hu]

/-- This also implies Z > due / (1 + 2 due). -/
theorem last : t.due^2 * (1 - t.Z)^4 < t.Z * (t.Z - t.M) := by
  have hf := h.weighted
  have hx := t.xp
  have hd := t.δp
  have hn := t.np
  rw [due_sq,z_minus,zm_ratio,Z]
  field_simp
  linarith only [hf]

theorem pad : t.due / (1 + 2 * t.due) < t.Z := by
  have hd := t.due_pos
  have hz := t.Zp
  have hn := sub_pos.mpr t.Z1
  have he : t.due * (1 - t.Z)^2 < t.Z := by
    apply lt_of_pow_lt_pow_left₀ 2 hz.le
    rw [mul_pow,← pow_mul]
    exact h.last.trans (by linarith only [mul_pos hz t.Mp])
  rw [div_lt_iff₀ (by positivity)]
  linarith only [he,mul_pos hd (sq_pos_of_pos hz)]

theorem relative : 1 - t.v * t.X < 5 * t.Z / (1 - t.Z) := by
  have hx := t.xp
  have hd := t.δp
  rw [z_minus,X,Z]
  field_simp
  linarith only [h.gap]

end Outer
end Layout
end SPR.N9.SingleScale
end
