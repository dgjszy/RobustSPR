import SPR.N8.Five.Gain
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Turning the derivative comparison into a strict order
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

private theorem weighted {m p k χ z A ζ a b : ℝ}
    (h : k * χ ^ 2 * a ≤ 2 * (p - m) + k * b)
    (hg : m ≤ p) (hb : 0 ≤ b) (he : k * ζ = A)
    (ha : 0 < A) (hp : 0 < ζ) (ht : 0 < z) (hz : z < χ * A) :
    a * z ^ 2 ≤ 2 * (p - m) * A * ζ + b * A ^ 2 := by
  rcases le_total a 0 with h₀|h₀
  · exact (mul_nonpos_of_nonpos_of_nonneg h₀ (sq_nonneg _)).trans
      (add_nonneg (by have := sub_nonneg.mpr hg; positivity) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hz.le 2) h₀)
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos ha hp).le,
    congrArg (fun t => t*A*(χ^2*a-b)) he]

theorem order {m p k χ ζ : ℝ} {G Z A J : ℝ → ℝ}
    (h : Gain m p χ k G) (hj : Up p J)
    (he : k * ζ = A p) (ha : 0 < A p) (hp : 0 < ζ)
    (ht : 0 < Z m) (hz : Z m < χ * A p) (hd : HasDerivAt A ζ p)
    (hv : ∃ d, HasDerivAt Z d m ∧ Z m * d < A p * ζ) :
    ∃ a b, HasDerivAt (fun t => G t * Z t ^ 2) a m ∧
      HasDerivAt (fun t => G t * A t ^ 2 + J t) b p ∧ a < b := by
  obtain ⟨a,da,hl⟩ := hv
  obtain ⟨_,c,dc,hc⟩ := hj
  obtain ⟨hm,hg,u,v,du,dv,hb,h⟩ := h
  refine ⟨_,_,du.mul (da.fun_pow 2),(dv.mul (hd.fun_pow 2)).add dc,?_⟩
  norm_num
  linarith only [weighted h hg hb he ha hp ht hz,mul_lt_mul_of_pos_left hl hm,hc]

end
end SPR.N8.Five
