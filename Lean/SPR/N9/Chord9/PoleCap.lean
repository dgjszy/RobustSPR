import SPR.N9.Chord9.EarlyLine

/-!
# Move the weak pole to the bound read from both early rows

For an increasing candidate pole below the third location, both positive
ratios in the test strictly decrease. The endpoint P is permitted.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split

variable (M : Face) {i j : ℝ}

/-- The abscissa of the zero of the early line. -/
def intercept := (b M - a M + A M * a M + B M * b M) / (A M + B M)

theorem intercept_gt : c M < intercept M := by
  rw [intercept,lt_div_iff₀ (add_pos (Ap M) (Bp M))]
  have he := line_neg M
  unfold line at he
  linarith only [he]

/-- Upper bound common to the pole test and the low pair. -/
def stop := max (R M) (min (P M) (intercept M))

theorem stop_gt : c M < stop M :=
  lt_of_lt_of_le (lt_min (cP M) (intercept_gt M)) (le_max_right _ _)

theorem stop_le : stop M ≤ P M :=
  max_le (E M).rs.le (min_le_left _ _)

theorem stop_ge : R M ≤ stop M := le_max_left _ _

theorem TP : 0 < (tracks M).threshold :=
  lt_trans (by norm_num : (0 : ℝ) < 17 / 12) (middle_rows M).1

theorem ug : u M < γ M := (uz M).trans ((E M).ik.trans (E M).kg)
theorem gk : γ M < k M := (tracks M).last

private theorem move_ratio {A B a b c d i j : ℝ} (ha : j < a) (hb : a < b)
    (hc : j < c) (hd : c < d) (hij : i < j) (hA : 0 < A)
    (ht : A * ((a - i) * (c - i)) < B * ((b - i) * (d - i))) :
    A * ((a - j) * (c - j)) < B * ((b - j) * (d - j)) := by
  have h₁ := mul_pos (sub_pos.mpr (ha.trans hb)) (sub_pos.mpr (hc.trans hd))
  have h₂ := mul_pos (sub_pos.mpr (hij.trans (ha.trans hb)))
    (sub_pos.mpr (hij.trans (hc.trans hd)))
  have h₃ := (chain (ratio_step hij ha hb) (ratio_step hij hc hd)).2
  rw [div_mul_div_comm,div_mul_div_comm] at h₃
  rw [← div_lt_iff₀ h₁,mul_div_assoc]
  rw [← div_lt_iff₀ h₂,mul_div_assoc] at ht
  exact (mul_lt_mul_of_pos_left h₃ hA).trans ht

theorem move_test (hij : i < j) (hj : j ≤ P M) (ht : test M i) : test M j := by
  have ha := hj.trans_lt (Pu M)
  have hl := ha.trans ((uz M).trans (zl M))
  have h₁ := mul_pos (mul_pos (TP M) (sub_pos.mpr ((ug M).trans (gk M))))
    (sub_pos.mpr ((eP M).trans (E M).si))
  let hb := (u M - R M) * (γ M - u M)
  have hm := move_ratio (B := hb) ha (us M) hl (lh M) hij h₁
  unfold hb at hm
  unfold test at ht ⊢
  have hf := hm (by simpa only [mul_comm,mul_left_comm,mul_assoc] using ht)
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hf

theorem stopped : test M (stop M) :=
  move_test M (stop_gt M) (stop_le M) (constraints M).2

end SPR.N9.Chord9.Free
end
