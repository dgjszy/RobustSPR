import SPR.N8.Radius.Peak

/-!
# A simultaneous earlier reading of all five monomials
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

def shrink (Z t : ℝ) := (Z-t)/Z
def loss (Z : ℝ) := shrink Z P.R * shrink Z P.H

theorem shift (h : Small P.toFrame) {Z : ℝ} (hz : P.p₀ < Z) :
    P.S P.L (P.earlier Z) ≤ P.S P.L P.t * (loss P Z * shrink Z P.A ^ 2 * zed Z ^ 4) := by
  obtain ⟨hs,ht⟩ := P.range' hz
  have ha := P.BA.trans (P.Ap₀.trans hz)
  have hp := zero_lt_one.trans (P.p₀p.trans hz)
  have hh := P.HI.trans P.IB
  have hr := P.RC.trans (P.CH.trans hh)
  have hj := P.JR.trans hr
  have he : shrink Z P.B^2 ≤ loss P Z := by
    rw [pow_two]
    unfold loss shrink
    have := sub_pos.mpr ha
    have := sub_pos.mpr (hr.trans ha)
    gcongr
  have h₁ : shrink Z P.J^2 ≤ zed Z^2 := by
    have := sub_pos.mpr (hj.trans ha)
    unfold shrink zed
    gcongr
    exact P.Jp.le
  have h₂ : P.L.val (P.earlier Z)/P.L.val P.t ≤ zed Z^2 := by
    have hf := ratio h hs ht
    rw [P.center Z hz,mul_pow] at hf
    rw [P.center Z hz,div_le_iff₀ P.lp]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    unfold zed
    linarith only [hf]
  rw [P.mainShift Z hz,show zed Z^4 = zed Z^2*zed Z^2 by ring]
  have h₃ := div_nonneg (P.L.nn (P.hpos.trans hs).le) P.lp.le
  have := P.spos'
  have := sq_nonneg (shrink Z P.B) |>.trans he
  have hx := mul_le_mul h₁ h₂ h₃ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ P.spos'.le
  rw [mul_assoc (_ * _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right he (sq_nonneg _)) hx
    (mul_nonneg (sq_nonneg _) h₃) (mul_nonneg this (sq_nonneg _))

end
end SPR.N8.Radius
