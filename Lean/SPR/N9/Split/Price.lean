import SPR.N9.Split.Window

/-!
# The shifted reading dominates its lower functional at every interior position
-/

namespace SPR.N9.Split

noncomputable section

namespace Window

variable (W : Window) {t : ℝ}

theorem paid (h₀ : 0 ≤ t) (ht : t < W.x) :
    gain W.c (1 + inc W.c W.e (W.q t) * (1-W.u)) < W.S.price t + W.S.bonus t := by
  have hA := inc_pos W.cp W.ep.le (W.qp ht).le
  have h₁ := add_pos zero_lt_one (mul_pos hA (sub_pos.mpr W.uu))
  have h₂ := add_lt_add_right (W.increases ht) 1
  apply lt_trans (gain_strict W.cp.le h₁ h₂)
  have h₃ := ht.trans W.xu
  have hv := W.pos.bonus_bound h₃
  have ha := W.pos.shift h₀ h₃
  have hb := div_lt_div_of_pos_right W.compare (h₁.trans h₂)
  unfold gain
  linarith only [ha,hb,hv]

theorem beats (h₀ : 0 ≤ t) (ht : t < W.x) (hq : W.q t < 2) :
    bound W.c W.e (W.q t) < W.actual t := by
  unfold actual
  apply lt_trans (lift_gain W.cp W.cu W.ep.le (W.qp ht) hq W.up W.uu)
  rw [← W.factor ht]
  exact mul_lt_mul_of_pos_left (W.paid h₀ ht)
    (div_pos (sub_pos.mpr (ht.trans W.xy)) (sub_pos.mpr ht))

/-- A single bound from any earlier position z between the two comparison points. -/
theorem all_later {z : ℝ} (hl : W.S.z ≤ z) (hz : z < W.x)
    (hq : W.q z ≤ 2 - 3 * W.c / 2) (hzt : z < t) (ht : t < W.x) :
    17/12 < bound W.c W.e (W.q z) ∧ bound W.c W.e (W.q z) < W.actual t := by
  have hlq : W.q t < W.q z :=
    div_lt_div_of_pos_right (sub_lt_sub_left hzt _) W.g
  have hs : W.q z ≤ W.e := div_le_div_of_nonneg_right (sub_le_sub_left hl _) W.g.le
  exact ⟨floor_gain W.cp W.cu (W.qp hz).le hq hs,
    (bound_drop W.cp W.ep.le (W.qp ht).le hlq).trans
      (W.beats ((W.S.zz.le.trans hl).trans hzt.le) ht (by linarith only [hlq,hq,W.cp]))⟩

end Window
end
end SPR.N9.Split

