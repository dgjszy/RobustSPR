import SPR.N9.Initial.Restore
import SPR.N9.Initial.Input
import SPR.N9.Initial.Clash

/-!
# Using the exact central value and derivative with the same masses
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Scan

open Slant (Axis)

variable {B : Data} (F : Axis B)


open Slant.Axis (diff V T₀ R₀)

theorem value :
    (T F - a F) ^ 2 * (T F + n F) ^ 2 * (T F + x F) ^ 2 * (T F - 1) * (T F + 1 - s F) ≤
      (T F - c F) * (T F + k F) * (T F + K F) * F.D (-F.h) * (T F) ^ 5 := by
  have hg : 1 + F.s * (-F.h) + F.r * (-F.h) ^ 2 = g F := by unfold g; ring
  have h := F.leftDiff
  rw [diff,V,R₀,T₀,plus,plus,minus,hg,minus,plus,plus,sub_eq_zero] at h
  have he : (((T F + n F) / T F) * ((T F + x F) / T F)) ^ 2*
      (((T F - a F) / T F) ^ 2 * g F) =
      (T F - c F) / T F * ((T F + k F) / T F) * ((T F + K F) / T F) * F.D (-F.h) := h
  have := tp F
  field_simp at he
  have h₁ : 0 ≤ (T F - a F) ^ 2 * (T F + n F) ^ 2 * (T F + x F) ^ 2 := by positivity
  refine (mul_assoc _ (T F - 1) (T F + 1 - s F)).trans_le ?_
  apply (mul_le_mul_of_nonneg_left (gBound F) h₁).trans
  exact le_of_eq (by linear_combination (T F) ^ 2 * he)

include F in
theorem impossible (Z : Front B) (hm : B.L.m < 0) (hd : B.L.p < B.L.m ^ 2) : False := by
  obtain ⟨hx,hc,ha,hs,hy⟩ := rates F Z hm hd
  exact clash hx (div_le_div_of_nonneg_right F.xn.le F.tp.le) hc (cp F)
    ha hs (ct F) (div_pos F.kp F.tp) (div_lt_div_of_pos_right F.kx F.tp)
    hy (sub_lt_self _ (mul_pos F.hp F.tp)) (yy F) (pn F) (bound F) (slope F) (value F)

end Scan

end
end SPR.N9.Initial

