import SPR.N8.Radius.Small
import SPR.N8.TailPeak.Threshold

/-!
# The lower curvature estimate with the residual contribution retained
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

theorem curve (h : Small P.toFrame) :
    2 * P.A ^ 2 + 2 * (P.β - 1) < P.curve := by
  have ht := P.lowerCurve (alpha h) (le_refl P.β) (by norm_num)
  unfold minimum at ht
  linarith only [ht]

theorem budgetOf (h : Small P.toFrame) (hl : P.j * P.t < P.h * P.l) :
    Budget P := by
  have hg : 2 ≤ 2*P.A := by linarith only [P.Ap]
  have hs : 2*P.A < P.slope := by linarith only [P.lowerSlope,alpha h]
  have hu := mul_pos zero_lt_two (sq_pos_of_pos (zero_lt_one.trans P.Ap))
  have hc : 2 * P.A ^ 2 < P.curve := by linarith only [curve P h,beta h]
  have ht : 5 / 2 ≤ P.G := by
    rcases le_total P.A (3/2) with ha|ha
    · have hx : 2 < P.curve := by nlinarith only [P.Ap,hc]
      exact (P.threshold (hg.trans_lt hs) hx ha (Conditions.chord hl)).le
    linarith only [ha,hs,P.sg]
  obtain ⟨he,hv,hh⟩ := P.budget hu hc hg hs ht
  exact ⟨hv,he,hg.trans (hs.le.trans P.sg),ht,hh,Conditions.chord hl⟩

theorem boundBend {m : ℝ} (hm : P.e < m - 1) : P.bend m ≤ P.V m := by
  have hh : 0 < P.charge m-P.cost m := by
    unfold charge cost pace e
    linarith only [P.gap_b,P.BA]
  linarith only [P.changeBound (m := m),mul_pos hh
    (show 0 < m-P.e+P.ℓ by linarith only [hm,P.ℓp])]

def probe := P.A+2*P.e
theorem later : P.p₀ < probe P := by unfold probe e; linarith only [P.Ap₀]

end
end SPR.N8.Radius
