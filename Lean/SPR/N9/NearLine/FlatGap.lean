import SPR.N9.NearLine.Step
import SPR.N9.NearLine.Eliminate

/-!
# The early and late comparisons are incompatible for zero slope
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

namespace Secant
variable {V : View} (H : V.Secant 0)
include H

theorem early_gap :
    V.bidFlat * (V.E - (V.n - V.h)) * (V.z - (V.n - V.h)) < V.massFlat := by
  have hv := V.v1.trans V.oneH
  have h₁ := sub_pos.mpr hv
  have h₂ := sub_pos.mpr V.oneH
  have he : V.m * V.bidFlat < V.flat 1 - V.flat V.v := by
    linarith only [H.high_flat,H.low_flat]
  rw [V.flat_eq one_pos V.oneH.ne' V.oneL,V.flat_eq V.vp hv.ne' (V.v1.trans V.oneL)] at he
  have hm := V.mp
  field_simp at he
  rw [show V.E - (V.n - V.h) = V.h - V.v by unfold E z m; ring,
    show V.z - (V.n - V.h) = V.h - 1 by unfold z; ring]
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [he]

theorem whole_gap :
    V.massFlat * (V.p - V.n + V.E) <
      V.allowance * (V.E - (V.n - V.h)) * (V.p - V.n + (V.n - V.h)) := by
  have hv := V.v1.trans V.oneH
  have h₁ := sub_pos.mpr hv
  have h₂ := sub_pos.mpr V.hP
  have h₃ : V.Ω - V.Y * V.Ω / V.γ < V.allowance := by
    have hn := V.n_pos
    have hg := V.γp
    have ho := V.Ωp
    have he := V.inv_bound
    rw [div_lt_div_iff₀ hn hg] at he
    unfold allowance z
    field_simp
    linarith only [mul_lt_mul_of_pos_left he ho]
  have he := (sub_lt_sub H.low_flat H.late_flat).trans h₃
  rw [V.flat_eq V.vp hv.ne' (V.v1.trans V.oneL),V.flat_eq V.pp V.hP.ne V.pl,
    ← neg_sub V.p V.h] at he
  field_simp at he
  unfold E z m
  linarith only [he]

theorem last_gap : (V.δ - V.n) * V.chargeFlat * (V.n - V.h) * (V.p - V.n + (V.n - V.h)) <
    V.massFlat * (V.p - V.n) := by
  have he := H.cost_flat
  rw [V.flat_diff V.hn V.nl] at he
  have hh := sub_pos.mpr V.hP
  have hn := sub_pos.mpr V.hn
  field_simp at he
  linarith only [he]

/-- Low forces a strictly positive last slope. -/
theorem flat_exit : False := by
  have h := NearLine.eliminate V.bidFlat_pos V.chargeFlat_pos V.allowance_pos
    (sub_pos.mpr V.hn) (sub_lt_sub_left V.oneH _) (show V.z < V.E from
      lt_add_of_pos_right _ V.mp) (sub_pos.mpr V.np') (sub_lt_sub_right V.pδ _)
    H.early_gap H.whole_gap H.last_gap
  rw [show V.δ - V.n + V.E = V.width + V.m by unfold E z width; ring,
    show V.δ - V.n = V.width - V.z by unfold width z; ring,
    show V.E - V.z = V.m by unfold E; ring] at h
  exact (not_lt_of_ge (V.one_nonneg H.low)) h

end Secant

end SPR.N9.FreeRate.View
end
