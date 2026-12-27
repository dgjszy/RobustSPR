import SPR.N9.Twelve.Last

/-!
# Trace bound with a strict last gap and no sign assumption on the centre
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

namespace Live
variable {D} (h : D.Live)
include h

theorem close_gap (hm : 2 * D.L.m ≤ D.β + D.ν - D.α) : D.n-h.last < D.g := by
  have ht := D.νδ.trans h.left
  have hv := D.βk.trans (D.kγ.trans D.γν)
  have hb := hv.trans ht
  have he := (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans
     (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hν))))))))))))
  have h₁ : (h.last-D.β)*(h.last-D.ν+D.α) ≤ D.L.val h.last := by
    have hg : 0 < 2*h.last - (D.β+D.ν-D.α) := by linarith only [ht,hb,D.αp]
    have hu : (2*h.last-(D.β+D.ν-D.α))^2 ≤ (2*(h.last-D.L.m))^2 := by
      apply pow_le_pow_left₀ hg.le _ 2
      linarith only [hm]
    linarith only [hu,sq_nonneg (D.β-D.ν+D.α),h.square h.last]
  have h₂ : h.last*(h.last-D.β)*(h.last-D.ν) ≤ (h.last-D.α)*D.L.val h.last := by
    have hf := mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr (he.trans ht)).le
    linarith only [hf,mul_pos (sub_pos.mpr hb) (mul_pos D.αp (sub_pos.mpr he))]
  have hp := mul_pos (mul_pos (D.αp.trans (he.trans ht)) (sub_pos.mpr hb)) (sub_pos.mpr ht)
  apply lt_of_mul_lt_mul_right _ hp.le
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr h.right).le) ?_
  rw [← mul_assoc]
  exact h.fee

/-- Both forms of the twelfth-root estimate use the same earlier comparison point z. -/
theorem centre :
    min (D.τ+(D.η-D.a)+(D.π-D.b)+(D.d-D.i)+D.x+D.z-D.m)
      (D.β+D.ν-D.α) < 2*D.L.m := by
  rcases lt_or_ge (D.β+D.ν-D.α) (2*D.L.m) with hs|hs
  · exact min_lt_of_right_lt hs
  apply min_lt_of_left_lt
  have he := h.lower_sum
  unfold tracePrice at he
  linarith only [he,h.close_gap hs]

theorem centre_short (hs : D.α + D.τ ≤ D.ν) :
    D.τ+D.x+D.z-D.m < 2*D.L.m := by
  apply lt_of_le_of_lt _ h.centre
  apply le_min
  · linarith only [D.aρ,D.ρη,D.bc,D.cπ,D.id']
  · linarith only [D.xβ,D.zm,hs]
end Live

end
end SPR.N9.Twelve.Frame
