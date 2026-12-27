import SPR.N8.High33.Trial
import SPR.N8.High33.PairPrice

/-!
# All five readings with one coefficient
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

variable (h : R.Angular)
include h

theorem exact_factor (hc : R.C ≤ 1) {t : ℝ} (hu : 1 ≤ R.U t) :
    R.α * (R.q - R.A) / (R.q - R.i) ≤ R.χ t / (R.χ R.q * R.f R.q) * R.premium := by
  apply H.actual_factor (H.final_pos h) hu
  have hp := mul_pos H.fq (div_pos (sub_pos.mpr H.Aq) (sub_pos.mpr H.iq))
  have h₁ := mul_le_mul h.ub H.factorQ_bound hp.le (h.uq.trans_le h.ub).le
  have h₂ := (mul_le_mul_of_nonneg_left h₁ H.α_pos.le).trans (H.α_cover hc)
  rw [Frame.χ]
  convert div_le_div_of_nonneg_right h₂ H.βp.le using 1
  ring

theorem exact_v (hc : R.C ≤ 1) : R.α * (R.Y - R.v) < (H.exactTest h).V := by
  change _ < (H.exactTrial h).J R.v
  rw [H.exact_eq h, H.atV]
  convert H.actual_v H.α_pos (H.exact_factor h hc h.uv) using 1
  ring

theorem exact_x (hc : R.C ≤ 1) :
    R.α * ((1 - R.A) * R.b 1 * (R.C / R.z)) < (H.exactTest h).X := by
  change _ < -(H.exactTrial h).J 1
  rw [H.exact_eq h, ← neg_div, H.atX]
  convert H.actual_x H.α_pos (H.exact_factor h hc h.ux) using 1
  ring

theorem high_demand (hc : R.C ≤ 1) : R.Demand R.α (R.α * R.tA) 1 := by
  have hv := H.exact_v h hc
  have hx := H.exact_x h hc
  have he : (H.exactTest h).e = R.γ := rfl
  have h₁ := mul_lt_mul_of_pos_left H.sum_premium H.α_pos
  have h₂ := mul_lt_mul_of_pos_left (sub_lt_sub_right H.Y1 R.v) H.α_pos
  have h₃ := mul_pos H.α_pos (mul_pos (mul_pos (sub_pos.mpr H.A1) (H.bpos one_pos))
    (div_pos H.Cp H.zp))
  refine (H.exactTest h).combine H (H.α_pay hc) (h₂.trans hv).le ?_
    H.gn.le (add_pos (sub_pos.mpr H.γ1) (h₃.trans hx)) one_pos ?_
  · unfold Frame.m at *
    linarith only [hv, hx, h₁]
  · rw [one_mul, le_div_iff₀ (sub_pos.mpr H.yp'), he]
    exact (H.exact_y h).le.trans (le_add_of_nonneg_left (sub_pos.mpr H.γy).le)

end Valid

end
end SPR.N8.Tail33
