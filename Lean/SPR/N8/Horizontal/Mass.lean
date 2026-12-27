import SPR.N8.Horizontal.Interpolation

/-!
# Spending the second upper even root on both sides

At c replace β−c by u−c from below. At d replace d−β by d−u from above.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

private theorem divide {a b w y p u v z g r X : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hp : 0 < p) (hu : 0 < u) (hv : 0 < v) (hz : 0 < z)
    (hg : 0 < g) (hr : 0 < r) (h : a ^ 2 * b ^ 2 * w ^ 2 * y ^ 2 = X * (p * z * g * r)) :
    X / (a * v * w) = a * b ^ 2 * w / (p * u * v) * (y ^ 2 / (g * r)) * (u / z) := by
  field_simp
  linarith only [h]

theorem c_bound :
    -even P.toLayout P.c / ((P.c - P.a) * (P.v - P.c) * (P.w - P.c)) ≤
      P.toLayout.first * ((P.y - P.c) ^ 2 / ((P.g - P.c) * (P.δ - P.c))) := by
  have hg := sub_pos.mpr (P.cw.trans P.wg)
  have hd := sub_pos.mpr (P.cw.trans P.wδ)
  have h := P.at_c
  rw [P.square,mul_assoc] at h
  have hh := mul_left_cancel₀ P.positive.ne' h
  rw [sq,upper,sub_sq_comm P.a,sub_sq_comm P.b,← neg_sub P.c P.α] at hh
  rw [divide (sub_pos.mpr P.ac) (b := P.c-P.b) (y := P.y-P.c) (sub_pos.mpr P.cw)
    (sub_pos.mpr P.αc) (sub_pos.mpr P.cu) (sub_pos.mpr P.cv) (sub_pos.mpr P.cβ)
    hg hd (hh.trans (by ring))]
  apply mul_le_of_le_one_right
  · exact mul_nonneg P.first_pos.le (by positivity)
  · exact (div_le_one (sub_pos.mpr P.cβ)).mpr (sub_le_sub_right (P.ui.trans P.iβ).le _)

theorem d_bound :
    P.toLayout.last * ((P.y - P.d) ^ 2 / ((P.g - P.d) * (P.δ - P.d))) ≤
      even P.toLayout P.d / ((P.d - P.a) * (P.d - P.v) * (P.w - P.d)) := by
  have hg := sub_pos.mpr P.dg'
  have hd := sub_pos.mpr (P.toLayout.dw.trans P.wδ)
  have h := P.at_d
  rw [P.square,mul_assoc] at h
  have hh := mul_left_cancel₀ P.positive.ne' h
  rw [sq,upper,sub_sq_comm P.a,sub_sq_comm P.b,← neg_sub P.d P.α,← neg_sub P.d P.β] at hh
  rw [divide (sub_pos.mpr (P.ac.trans P.cd)) (b := P.d-P.b) (y := P.y-P.d)
    (sub_pos.mpr P.toLayout.dw) (sub_pos.mpr (P.αc.trans P.cd)) (sub_pos.mpr P.ud)
    (sub_pos.mpr P.vd) (sub_pos.mpr P.βd) hg hd (hh.trans (by ring))]
  apply le_mul_of_one_le_right
  · exact mul_nonneg P.last_pos.le (by positivity)
  · exact (one_le_div (sub_pos.mpr P.βd)).mpr (sub_le_sub_left (P.ui.trans P.iβ).le _)

theorem gain :
    P.d - P.c < P.toLayout.first * ((P.y - P.c) ^ 2 / ((P.g - P.c) * (P.δ - P.c)))-
      P.toLayout.last * ((P.y - P.d) ^ 2 / ((P.g - P.d) * (P.δ - P.d))) :=
  P.reading.trans_le (sub_le_sub P.c_bound P.d_bound)

end Data

end
end SPR.N8.Horizontal
