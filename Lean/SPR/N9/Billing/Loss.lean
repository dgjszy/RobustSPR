import SPR.N9.Billing.Cost
import SPR.N9.Billing.Sum

/-!
# Two lower bounds for F from the same weights
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def alive := (1 - S.t * S.K) * (1 - S.t * S.H)
def tail := S.alive * (1 + S.t * S.p) * S.total S.t

theorem alive_pos : 0 < S.alive := mul_pos (good S.tp.le S.t1 (S.KV.trans S.V1).le)
  (good S.tp.le S.t1 (S.HV.trans S.V1).le)
theorem vgood : 0 < 1 - S.t * S.V := good S.tp.le S.t1 S.V1.le
theorem ngood : 0 < 1 + S.t * S.n := add_pos one_pos (mul_pos S.tp S.np)
theorem pg : 0 < 1 + S.t * S.p := add_pos one_pos (mul_pos S.tp S.pp)

theorem γ_bound : S.Γ * (1 + S.t * S.n) ≤ (1 - S.t * S.V) * S.tail := by
  have h := good S.tp.le S.t1 (S.DV.trans S.V1).le
  have hp := S.ngood
  have he : S.Γ * (1 + S.t * S.n) =
      (1 - S.t * S.V) ^ 2 * S.tail / (1 - S.t * S.D) := by
    rw [Γ,mult,tail,alive]
    generalize S.t = t, S.D = d, S.n = n at h hp ⊢
    field_simp
  rw [he,div_le_iff₀ h,sq,mul_assoc,mul_comm (1 - S.t * S.V) S.tail,← mul_assoc,
    mul_comm S.tail (1 - S.t * S.V)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left S.DV.le S.tp.le) 1) (mul_pos S.vgood
      (mul_pos (mul_pos S.alive_pos S.pg) (S.total_pos S.tp.le S.t1))).le

theorem lower {x : ℝ} (h : S.tail ≤ 1 + S.t * (S.n + x)) :
    (S.V - S.F) * (1 + S.t * S.n) ≤ (1 - S.t * S.V) * x := by
  have hh := S.γ_bound.trans (mul_le_mul_of_nonneg_left h S.vgood.le)
  rw [S.gamma] at hh
  apply le_of_mul_le_mul_left _ S.tp
  linarith only [hh]

theorem gain₁ :
    (S.V - S.F) * (1 + S.t * S.n) ≤ (1 - S.t * S.V)*
      (S.p * (1 - S.m) - S.n - S.m * (S.K + S.H - S.t * S.K * S.H)) := by
  apply S.lower
  have ht : S.tail = S.alive * S.m + (1 + S.t * S.p) * (S.alive * S.high S.t) := by
    rw [tail,total,mul_add,mul_assoc S.alive,
      mul_div_cancel₀ _ S.pg.ne']
    ring
  rw [ht]
  have hh := mul_le_mul_of_nonneg_left S.analytic_bound S.pg.le
  rw [alive]
  linarith only [hh]

theorem gain₂ :
    (S.V - S.F) * (1 + S.t * S.n) ≤ (1 - S.t * S.V)*
      (S.m * (1 - S.K - S.H + S.t * S.K * S.H) / (1 - S.t) - S.n) := by
  apply S.lower
  have ht : S.tail = S.alive * S.m + S.alive * S.high S.t + S.t * S.alive * (S.p * S.high S.t) := by
    rw [tail,total,mul_add,mul_assoc S.alive,mul_div_cancel₀ _ S.pg.ne']
    ring
  rw [ht]
  have hx : S.p * S.high S.t < S.m / (1 - S.t) := by
    rw [lt_div_iff₀ (sub_pos.mpr S.t1)]
    linarith only [S.sum_price]
  have hy : S.alive * S.high S.t ≤ 1 - S.m := S.analytic_bound
  apply le_trans (add_le_add (add_le_add_right hy _)
    (mul_le_mul_of_nonneg_left hx.le (mul_pos S.tp S.alive_pos).le))
  rw [alive]
  have hp := sub_pos.mpr S.t1
  generalize S.t = t, S.K = k, S.H = h, S.n = n at hp ⊢
  field_simp
  exact le_of_eq (by ring)

end Site

end
end SPR.N9.Billing

