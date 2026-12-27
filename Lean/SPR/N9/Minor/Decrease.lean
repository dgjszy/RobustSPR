import SPR.N9.Minor.Identity
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The late contacts force strict decrease before the first odd mark
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

open Filter Topology

theorem bg : L.b < L.g := L.bu.trans (L.uf.trans L.fg)

theorem local_jet {R : ℝ → ℝ} (he : ∀ x, 0 < L.b + x → L.b + x < L.g → R x = L.Y (L.b + x))
    {t : ℝ} (ht : 0 < L.b + t) (hg : L.b + t < L.g) (hz : L.Q.eval (L.b + t) = 0) :
    R t = 0 ∧ deriv R t = 0 := by
  have hv : R t = 0 := by rw [he t ht hg,Y,hz,mul_zero,zero_div]
  refine ⟨hv,IsLocalMin.deriv_eq_zero ?_⟩
  have hc : ContinuousAt (fun x : ℝ ↦ L.b + x) t := continuousAt_const.add continuousAt_id
  filter_upwards [hc.eventually (lt_mem_nhds ht),hc.eventually (gt_mem_nhds hg)] with x hx hy
  rw [hv,he x hx hy]
  exact div_nonneg (mul_nonneg L.amp_pos.le
    ((L.ok.sheet false true).nonneg _ (le_of_lt hx)))
    (mul_pos hx (L.tail_pos hy)).le

theorem decrease : (L.site.F + 1) * L.Y L.b + L.site.F * deriv L.Y L.b < 0 := by
  obtain ⟨a,c,k,h,hh,he⟩ := L.chart
  have ht := L.local_jet he (t := 1) (L.bv ▸ L.vp) (L.bv ▸ (L.vf.trans L.fg))
    (by rw [← L.bv]; exact L.b₁.zero false true (by decide) (by decide))
  have hf := L.local_jet he (t := L.site.F) (by rw [L.shiftF]; exact L.fp)
    (by rw [L.shiftF]; exact L.fg)
    (by rw [L.shiftF]; exact L.b₂.zero false true (by decide) (by decide))
  have hd : L.site.F < L.d - L.b := by rw [L.Feq]; exact sub_lt_sub_right L.fd _
  have hm : L.shape a c k h =ᶠ[𝓝 0] fun x ↦ L.Y (L.b + x) := by
    have hc : ContinuousAt (fun x : ℝ ↦ L.b + x) 0 := continuousAt_const.add continuousAt_id
    have hp : 0 < L.b + 0 := by simpa using L.bp
    have hu : L.b + 0 < L.g := by simpa using L.bg
    filter_upwards [hc.eventually (lt_mem_nhds hp),hc.eventually (gt_mem_nhds hu)] with x hx hy
    exact he x hx hy
  rw [← add_zero L.b,← deriv_comp_const_add L.Y L.b 0,← hm.deriv_eq,← hm.eq_of_nhds]
  exact L.site.opposite L.bp hh hd L.sats ht.1 hf.1 ht.2 hf.2
end Frame

end
end SPR.N9.Minor

