import SPR.N9.Diagonal.Origin
import SPR.N9.Diagonal.Bounds

/-!
# The constant terms already force a strict scale gap
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


theorem intercept : L.m * L.S₀ < L.g * L.S := by
  have h₁ : L.S₀ * L.A < L.S * L.M := by
    have h := strict_prod (L.ab.trans L.bu) (L.wy.trans L.yp) L.low.pos L.late.pos
    have h' := strict_prod L.cross h (mul_pos L.S₀p (mul_pos L.high.pos L.last.pos))
      (mul_pos L.low.pos L.late.pos)
    unfold A M
    linarith only [h']
  have h₂ := strict_prod h₁ L.AM (mul_pos L.S₀p L.Ap) L.Ap
  have h₃ := mul_lt_mul_of_pos_left h₂ L.mp
  have h₄ := mul_le_mul_of_nonneg_right L.relative L.Sp.le
  apply lt_of_mul_lt_mul_right _ (sq_nonneg L.A)
  linarith only [h₃,h₄]

theorem excess : L.δ * L.S < L.ε * L.S₀ := by
  have h := L.intercept
  unfold m g at h
  linarith only [h,L.scale]

theorem sum_gap : 0 < L.S₀ - L.S := by
  have mg : L.m < L.g := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg L.A)
    exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ L.AM L.Ap.le (by decide : 2 ≠ 0))
      L.mp).trans_le L.relative
  have h : L.K false < L.K true := by
    unfold m g at mg
    linarith only [mg,L.gap,L.bu,L.uv,L.yp,L.pq]
  apply sub_pos.mpr
  exact lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right h L.Sp).trans_le L.scale)
    (L.Kp false).le

theorem twice : 2 * L.S < L.ε := by
  have h := mul_lt_mul_of_pos_right L.gap L.Sp
  have g := mul_lt_mul_of_pos_right L.sums L.Sp
  apply lt_of_mul_lt_mul_right _ L.sum_gap.le
  linarith only [h,g,L.excess]

theorem extend : L.q + 2*L.p < L.z := by
  have h := L.twice
  unfold S ε at h
  have hu := L.m₁.pos
  linarith only [h,L.cu,L.iβ,L.ββ₀,L.β₀v,L.kv,L.oq,L.nζ,
    L.jζ,L.dγ₀,L.γ₀γ,L.late.pos,L.wγ,L.aα,L.low.pos,L.cβ,L.bu,L.bc,L.high.pos,hu]

theorem extend_l : 3*L.l < L.z := by
  linarith only [L.extend,L.lp,L.pq]

theorem ε_lt : L.ε < L.z-L.q+L.d := by
  unfold ε
  linarith only [L.cu,L.m₁.pos,L.iβ,L.ββ₀,L.β₀v,L.kv,L.oq,L.nl,L.lp,L.jl]

end
end SPR.N9.Diagonal.Layout

