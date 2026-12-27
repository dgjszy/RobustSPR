import SPR.N8.Radius.Restore
import SPR.N8.Radius.Necessary

/-!
# The chord inequality limits both contributions to the leading amplitude
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

variable {P} (B : Budget P)
include B

theorem amplitude {g n : ℝ} (D : Payments P.toFrame g n) (ha : 4 * P.A < 5)
    (hl : 1 < P.ℓ) :
    (g / P.t) * (P.p₀ * (P.A - 1)) ≤ 2 * (P.p₀ - 1) ^ 3 + 2 * P.p₀ ^ 3 * (P.A - 1) := by
  have hh := scaleBound D
  rw [rebuild] at hh
  have hp := zero_lt_one.trans P.p₀p
  have hg := P.gp'
  have he := P.ℓp
  have ht := sub_pos.mpr P.p₀G
  have hf := sub_pos.mpr P.Ap
  have hk := sub_pos.mpr P.p₀p
  have h₁ : (P.p₀-1)^3*P.G*P.ℓ/(P.p₀*(P.G-P.p₀)*(P.p₀+P.ℓ)) *
      (P.p₀*(P.A-1)) ≤ 2*(P.p₀-1)^3 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hd : P.G*(P.A-1)*P.ℓ ≤ 2*(P.G-P.p₀)*(P.p₀+P.ℓ) :=
      mul_le_mul (ratioGap P B ha) (le_add_of_nonneg_left hp.le) he.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hd (mul_pos (pow_pos hk 3) hp).le]
  have hz : (P.ℓ+1)^2 ≤ 2*P.ℓ*(P.p₀+P.ℓ) := by
    linarith only [mul_pos he hk,mul_pos (sub_pos.mpr hl) (add_pos he zero_lt_one)]
  have hm : P.G*(P.ℓ+1) ≤ P.p₀*(P.G+P.ℓ) := by linarith only [B.chord]
  have h₂ : (P.ℓ+1)^3*P.p₀*P.G/(P.ℓ*(P.G+P.ℓ)*(P.p₀+P.ℓ)) ≤ 2*P.p₀^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul hz hm (by positivity) (by positivity)) hp.le]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (mul_pos hp hf).le,
    mul_le_mul_of_nonneg_right hh (mul_pos hp hf).le]

end
end SPR.N8.Radius
