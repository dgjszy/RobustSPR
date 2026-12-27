import SPR.N8.Radius.Budget

/-!
# The long final distance comparison
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

theorem quota (B : Budget P) (hl : 12 < 4 * P.ℓ) :
    b₁ (4 * P.A) (4 * P.e) * (4 * P.ℓ) < upper (4 * P.A) (4 * P.e) ∨
    N 12 * b₁ (4 * P.A) (4 * P.e) * (4 * P.ℓ) < atThree (4 * P.A) (4 * P.e) := by
  have ht := income B
  rcases le_or_gt ((4*P.A+4*P.e-4)*a₀ (4*P.A) (4*P.e)) 0 with h|h
  · left
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*P.ℓ by linarith only [hl])
    norm_num [upper,N]
    linarith only [ht,h]
  · right
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*P.ℓ by linarith only [hl])
    norm_num [N,atThree,upper]
    linarith only [ht,mul_pos (sub_pos.mpr hl) h]

end
end SPR.N8.Radius
