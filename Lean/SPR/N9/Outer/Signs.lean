import SPR.N9.Ratio.Axes

/-!
# Crossing the last upper odd root in cell seven

Both lower odd readings remain negative. The true odd width divided
by the magnitude of that edge grows strictly across the two readings.
-/

namespace SPR.N9.Outer

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}

theorem third_negative (hs : K.Stable) (odd u : Bool) {t : ℝ}
    (h₃ : root hs odd u 2 < t) (h₄ : t < root hs odd u 3) :
    (edge K odd u).eval t < 0 := by
  rw [root_value hs,Fin.prod_univ_four]
  have h₁ := (root_order hs odd u (by decide : (0 : Fin 4) < 2)).trans h₃
  have h₂ := (root_order hs odd u (by decide : (1 : Fin 4) < 2)).trans h₃
  exact mul_neg_of_pos_of_neg (edge_lead hs odd u)
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))
      (sub_pos.mpr h₃)) (sub_neg.mpr h₄))

theorem after_positive (hs : K.Stable) (odd u : Bool) {t : ℝ}
    (h : root hs odd u 3 < t) : 0 < (edge K odd u).eval t := by
  rw [root_value hs]
  exact mul_pos (edge_lead hs odd u) (Finset.prod_pos fun i _ ↦ sub_pos.mpr
    ((root_order hs odd u).monotone (show i ≤ 3 by omega) |>.trans_lt h))

variable (x : Mark R 7 false) (y : Mark R 7 true) (l : Mark R 8 false)

theorem lower_tail {t : ℝ} (h₁ : x.x ≤ t) (h₂ : t ≤ l.x) :
    (edge K true false).eval t < 0 := by
  have he : root R.ref.stable true false 2 < root R.ref.stable true true 2 :=
    band_order R.ref.stable R.ref true 2
  exact third_negative _ _ _
    (he.trans ((x.after true true 2 (by decide) (by decide)).trans_le h₁))
    (h₂.trans_lt (l.before true false 3 (by decide) (by decide)))

include l in
theorem lower_growth :
    growth x.x y.x (edge K true false) < growth x.x y.x (width K true) := by
  have hxy := x.pair y
  have hl := y.lt l (by decide)
  have hx := lower_tail x l le_rfl (hxy.trans hl).le
  have hy := lower_tail x l hxy.le hl.le
  have ht := third_negative R.ref.stable true true
    (x.after true true 2 (by decide) (by decide)) (x.before true true 3 (by decide) (by decide))
  have hu := after_positive R.ref.stable true true (y.after true true 3 (by decide) (by decide))
  have hp := width_pos R.ref true x.pos
  have hq := width_pos R.ref true y.pos
  have h₁ : (width K true).eval x.x < -(edge K true false).eval x.x := by
    rw [width,eval_sub]; linarith
  have h₂ : -(edge K true false).eval y.x < (width K true).eval y.x := by
    rw [width,eval_sub]; linarith
  rw [growth,growth,← change_neg]
  exact change_lt (neg_pos.mpr hx) (neg_pos.mpr hy) hp hq
    ((mul_lt_mul_of_pos_right h₂ hp).trans (mul_lt_mul_of_pos_left h₁ hq))

end SPR.N9.Outer

