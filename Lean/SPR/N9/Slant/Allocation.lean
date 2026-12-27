import SPR.N9.Slant.Moments

/-!
# Two prices from exactly the same five masses
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)


theorem third :
    H₃ F.h F.t * F.β ≤ L₃ F.h F.t (delta F.h F.n F.x) := by
  rw [F.slope]
  have h₁ : 0 ≤ (F.h * F.t) ^ 2 - 4 * F.h * F.t + 6 := by
    linarith only [sq_nonneg (2 - F.h * F.t)]
  have hp := mul_nonneg (sq_nonneg F.t)
    (add_nonneg (add_nonneg (mul_nonneg h₁ (pos_p B 1))
      (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg (2 - F.h * F.t))) (pos_p B 2)))
      (mul_nonneg F.price_pos.le (pos_p B 3)))
  have he := congrArg (fun a => a * F.t ^ 2 * (coeff F.h F.t + 3 - F.h * F.t)) F.totalP
  unfold L₃ H₃ β coeff
  unfold coeff at he
  unfold priceD at hp
  linarith only [hp,he]

theorem rest :
    (1 + F.w / F.t) * (F.d₃ + F.w * F.β) - F.w / F.t * F.d₀ <
      (1 + F.w / F.t) * cost F.h F.n F.x F.w := by
  have := F.tp
  field_simp
  linarith only [F.cost_lt]

private theorem raw {b : ℝ} (hb : 0 < b) :
    F.t * H₂ F.h F.t b * F.β ≤
      F.t ^ 3 * (3 - F.h * F.t + 3 * b * (2 - F.h * F.t)) -
      F.t ^ 2 * (2 * b + F.h * F.t) * delta F.h F.n F.x+
      priceD F.h F.t * ((1 + b) * (F.d₃ + b * F.t * F.β) - b * F.d₀) := by
  rw [F.slope]
  have h₁ : 0 < 3 - F.h * F.t + 3 * b * (2 - F.h * F.t) := by
    linarith only [F.th',mul_pos hb (show 0 < 2 - F.h * F.t by linarith only [F.th'])]
  have h₂ : 0 < 3 - 2 * F.h * F.t + (4 - 3 * F.h * F.t) * b := by
    linarith only [F.th',mul_pos (show 0 < 4 - 3 * F.h * F.t by linarith only [F.th']) hb]
  have hp := mul_nonneg (pow_pos F.tp 3).le (add_nonneg
    (mul_nonneg h₁.le (pos_p B 1)) (mul_nonneg h₂.le (pos_p B 2)))
  have he := congrArg (fun a => a * F.t ^ 3 * (3 - F.h * F.t + 3 * b * (2 - F.h * F.t))) F.totalP
  unfold H₂ β d₀ d₃ coeff priceD
  linarith only [hp,he]

theorem second : F.t * H₂ F.h F.t (F.w / F.t) * F.β ≤
    L₂ F.h F.t (F.w / F.t) (cost F.h F.n F.x F.w) (delta F.h F.n F.x) := by
  have hr := F.raw (div_pos F.wp F.tp)
  rw [div_mul_cancel₀ _ F.tp.ne'] at hr
  unfold L₂
  linarith only [hr,mul_lt_mul_of_pos_left F.rest F.price_pos]

end Axis

end
end SPR.N9.Slant

