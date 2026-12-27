import SPR.N8.Vertical.Ratio
import SPR.N8.Vertical.Quartic

/-!
# A rational threshold for the small-radius alternative
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Scale

variable (F : Scale)

theorem small_cap :
    2 / 3 ≤ threshold F.O ∧ 0 < threshold F.O ∧ F.C.e * threshold F.O < F.O := by
  have h₁ : 2/3 ≤ threshold F.O := by unfold threshold; linarith only [sq_nonneg F.O]
  have h₂ : 0 < threshold F.O := by linarith only [h₁]
  have h₃ : 2*threshold F.O^2 ≤ 1+F.O^2 := by
    unfold threshold
    linarith only [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := 2) F.OP.le F.ot.le))
      (show 0 ≤ 2+18*F.O^2 by positivity)]
  refine ⟨h₁,h₂,?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 F.OP.le
  linarith only [F.light,mul_le_mul_of_nonneg_left h₃ (sq_nonneg F.C.e)]

theorem high (hg : F.C.g ≤ 1) : threshold F.O < F.η := by
  apply lt_of_mul_lt_mul_left _ F.C.ep.le
  rw [mul_comm F.C.e F.η]
  exact F.small_cap.2.2.trans (F.near_large hg)

end Scale

end
end SPR.N8.Vertical
