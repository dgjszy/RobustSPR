import SPR.N8.QuarticCost.Bracket

/-!
# The constant and linear coefficients for the projected-root reading
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

namespace Quote

variable {W : Window} (Q : Quote W)

theorem factor_eq (W : Window) : (1 + W.O) * factor W = major W :=
  mul_div_cancel₀ _ (add_pos zero_lt_one W.po).ne'

theorem constant :
    0 < 2 * main W Q.r * W.L + W.b * (2 * W.L * (1 - Q.r) - factor W * W.L-
      (factor W + (1 + W.z) * Q.r) * W.O) := by
  apply segment (mul_pos (mul_pos (by norm_num) Q.first) (lp W)) Q.cap (bn W)
  have h := Q.third _ (alt W)
  have hl := lp W
  field_simp at h
  rw [← factor_eq] at h
  linarith only [h]

theorem linear :
    0 < main W Q.r + 2 * slope W Q.r * W.L + W.b * (1 - Q.r - factor W) := by
  apply segment (add_pos Q.first (mul_pos (mul_pos (by norm_num) Q.sk) (lp W)))
    Q.cap (bn W)
  have h := Q.fourth _ (alt W)
  rw [← factor_eq] at h
  linarith only [h]

theorem polynomial :
    0 < (main W Q.r + slope W Q.r * W.L * w W) * (W.v + W.L)+
      W.b * ((1 - Q.r) * (W.v + W.L) - factor W * W.Z - (1 + W.z) * Q.r * W.O) := by
  have he : W.Z = W.v+W.O := by unfold Window.v; ring
  rw [he,wv]
  linarith only [Q.constant,mul_pos (mul_pos Q.linear (lp W)) Q.wp,
    mul_nonneg Q.sk.le (sq_nonneg (W.L*w W))]

end Quote

end
end SPR.N8.QuarticCost
