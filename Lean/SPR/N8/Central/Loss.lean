import SPR.N8.Central.LargePole
import SPR.N8.Middle.Residual

/-!
# When the first residue is large

Convert the ordered divided differences to two positive logarithmic
losses and the change bound used by the spacing argument.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle

variable {p : ℝ[X]} {r n a b x y : ℝ}

def negSlope (p : ℝ[X]) (r n t : ℝ) := -sec p r n t t / Z p r n t

theorem decreasing (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4)
    (hv : 0 ≤ J p n) (hr : r < a) (hab : a < b)
    (hx : b < x) (hy : x < y) (hn : y < n)
    (ha : 0 < Z p r n a) (hb : 0 < Z p r n b)
    (h : (x - r) * (y - r) * (y - r) < U p r n) (hs : Z p r n y < Z p r n x) :
    0 < negSlope p r n a ∧ 0 < negSlope p r n b ∧
      negSlope p r n b - negSlope p r n a ≤ (b - a) * (negSlope p r n a * negSlope p r n b) := by
  have h₁ := hr.trans (hab.trans hx)
  have h₂ := div_nonneg hv (sub_nonneg.mpr (h₁.trans (hy.trans hn)).le)
  obtain ⟨h₃,h₄,h₅⟩ := sec_order h₂ hr hab hx hy hn h
  have h₆ := sub_neg.mpr hs
  rw [sec_Z hd hp h₁ hy hn] at h₆
  have h₇ := h₅.trans (neg_of_mul_neg_right h₆ (sub_nonneg.mpr hy.le))
  have h₈ := neg_pos.mpr h₇
  refine ⟨div_pos (neg_pos.mpr (h₃.trans (h₄.trans h₇))) ha,div_pos h₈ hb,?_⟩
  apply logarithmic ha hb h₈ (sub_pos.mpr hab) (neg_le_neg h₄.le) (neg_le_neg h₃.le)
  linarith only [sec_Z hd hp hr hab (hx.trans (hy.trans hn))]

end
end SPR.N8.Central
