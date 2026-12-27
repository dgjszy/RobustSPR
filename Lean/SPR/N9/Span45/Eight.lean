import SPR.N9.Span45.Eliminate

/-!
# A strict improvement of the physical spacing bound
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

theorem rem_lt : L.rem < L.right L.p / (1+L.right L.p) := by
  have h : 1 < L.capital :=
    one_lt_mul_of_lt_of_le (lt_add_of_pos_right 1 L.bot_pos)
      (lt_add_of_pos_right 1 L.top_pos).le
  have hp := add_pos one_pos (L.rplus L.vp)
  unfold rem
  field_simp
  linarith only [h,L.fee_gt]

theorem projected :
    L.right L.d*(L.right L.d-L.right L.h)*(1+L.right L.p) <
      (6*L.right L.d+8)*(1+L.right L.d)*L.right L.p := by
  have hd := L.rplus L.vd
  have hp := L.rplus L.vp
  have h := L.estimate.trans (mul_lt_mul_of_pos_left L.rem_lt (by positivity))
  unfold distance at h
  field_simp at h
  linarith only [h]

/-- The same full-interval argument works if the two inner roots coincide. -/
theorem eight :
    (L.p-L.u)*(L.h-L.d)*(L.v-L.u) < 8*(L.h-L.v)*(L.d-L.u)^2 := by
  have he := L.projected
  have hp := L.rplus L.vp
  have hd := L.rplus L.vd
  have h : L.right L.d*(L.right L.d-L.right L.h)*(1+L.right L.p) <
      8*(1+L.right L.d)^2*L.right L.p := by
    linarith only [he,mul_pos hd (mul_pos (add_pos one_pos hd) hp)]
  have h₁ := sub_pos.mpr L.vp
  have h₂ := sub_pos.mpr L.vd
  have h₃ := sub_pos.mpr L.vh
  have h₄ := L.dl
  unfold right at h
  field_simp at h
  unfold len at h
  linarith only [h]

end
end SPR.N9.Across45.Layout
