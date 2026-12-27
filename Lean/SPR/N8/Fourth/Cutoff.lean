import SPR.N8.Fourth.Corner
import SPR.N8.Fourth.GrowthTest

/-!
# Exclusion of the singular edge before subdivision
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

namespace Window

variable (F : Window)

theorem cutoff : F.V < 999 / 1000 := by
  by_contra! hv
  have hh := F.short hv
  have he : F.t < F.r/4 := by
    linarith only [F.large,mul_lt_mul_of_pos_right hh F.rp]
  have hc : 2*F.t/F.k < F.r/2 := by
    rw [div_lt_iff₀ F.kp]
    linarith only [he,mul_lt_mul_of_pos_left F.ko F.rp]
  have ha : 3/4 < F.k-F.R := by linarith only [F.ko,hh]
  have hb : 9/10 < F.D := by linarith only [hv,F.vd]
  have h₁ := mul_le_mul ha.le hb.le (by norm_num) (by linarith only [ha])
  have h₂ : F.r/2 < F.r-2*F.t/F.k := by linarith only [hc]
  have h₃ := mul_le_mul h₁ h₂.le (by linarith only [F.rp]) (by linarith only [h₁])
  have ht := F.growth_test
  rw [max_eq_right (by linarith only [ha] : 0 ≤ F.k-F.R),
    max_eq_right (by linarith only [h₂,F.rp] : 0 ≤ F.r-2*F.t/F.k)] at ht
  linarith only [ht,h₃,mul_lt_mul_of_pos_right hh F.rp,F.tp,F.rp]

end Window

end
end SPR.N8.Fourth
