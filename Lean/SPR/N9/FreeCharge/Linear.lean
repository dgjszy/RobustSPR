import SPR.N9.FreeCharge.Normalized

/-!
# The weak third odd root controls the whole upper secant
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 SPR.N9.Chord12
variable (D : Frame)

def reserve (t : ℝ) := first D.α t * ((D.γ-t)/(D.m-t)) *
    ((D.ν-t)/(D.m-t)) * ((D.δ-t)/(D.n-t))

theorem reserve_drop (hv : D.ν < D.m) : D.reserve D.x ≤ D.reserve D.τ := by
  have ht := D.ατ.trans D.τx
  have hg := D.xγ.trans D.γν
  have he := hg.trans hv
  have hδ := D.xγ.trans (D.γν.trans D.νδ)
  have h₁ := first_drop D.αp D.ατ D.τx
  have h₂ := step_ratio D.τx D.xγ (D.γν.trans hv)
  have h₃ := step_ratio D.τx hg hv
  have h₄ := step_ratio D.τx hδ D.δn
  have hp : 0 < first D.α D.x := div_pos (D.αp.trans ht) (sub_pos.mpr ht)
  have hm := sub_pos.mpr he
  have ha := div_pos (sub_pos.mpr D.xγ) hm
  have hb := div_pos (sub_pos.mpr hg) hm
  have h₅ := mul_le_mul h₁ h₂ ha.le (hp.le.trans h₁)
  have h₆ := mul_le_mul h₅ h₃ hb.le ((mul_pos hp ha).le.trans h₅)
  exact mul_le_mul h₆ h₄ (div_pos (sub_pos.mpr hδ) (sub_pos.mpr (he.trans D.mn))).le
    ((mul_pos (mul_pos hp ha) hb).le.trans h₆)

namespace Live
variable {D} (h : D.Live)
include h

theorem linear_cap (hv : D.ν < D.m) :
    D.L.val D.x * (D.j-D.τ) < D.L.val D.τ * (D.j-D.x) := by
  have hh := D.xz.trans (D.zm.trans D.mj)
  have hj := sub_pos.mpr (D.τx.trans hh)
  have hp := D.normalized_pos D.ατ (D.τx.trans D.xγ) (D.τx.trans (D.xz.trans D.zm))
  have hr : 0 < D.reserve D.τ := pos_of_mul_pos_left hp hj.le
  apply lt_of_mul_lt_mul_right _ hr.le
  have he := h.ratio_bound
  change D.L.val D.x * (D.reserve D.τ * (D.j-D.τ)) <
    D.L.val D.τ * (D.reserve D.x * (D.j-D.x)) at he
  have ht := D.L.nn (D.αp.trans D.ατ).le
  linarith only [he,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (D.reserve_drop hv) (sub_pos.mpr hh).le) ht]

theorem linear_trace (hv : D.ν < D.m) :
    D.L.val D.τ < (D.j-D.τ)*(2*D.L.m-D.x-D.τ) := by
  have he := h.linear_cap hv
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr D.τx).le
  unfold Twin.Pair.val Twin.quad at *
  linarith only [he]
end Live

end
end SPR.N9.Twelve.Frame
