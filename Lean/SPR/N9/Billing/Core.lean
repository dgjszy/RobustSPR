import SPR.N9.Billing.Adjusted
import SPR.N9.Billing.Reserve

/-!
# Common lower expression after the equal-pair replacement
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def γ (f : ℝ) := S.δ * (1 - S.B * f)
def cost (f x : ℝ) := (x - S.γ f * hat S.B x) / S.B
def cp (f u : ℝ) := ((S.p - u * S.V) * (1 + S.p) + S.p * S.δ * f) / (1 + S.B * S.p)
def highSide (f : ℝ) :=
  f + S.ce f + 2 * S.cost f S.V + S.cost f S.K + S.cost f S.J - S.cost f S.L₁ +
    S.cost f S.Z + S.cost f S.N + S.cost f S.R₁
def joint (f : ℝ) :=
  S.eRate S.a + (S.m * S.p - (1 - S.m) * (2 * S.y)) - S.γ f * (S.eRate S.b + S.bound) - S.B * f
def core (f u : ℝ) := S.highSide f + S.m * S.cp f u - (1 - S.m) * (2 * S.cost f S.y)

theorem γp {f : ℝ} (hf : f ≤ S.V) : 0 < S.γ f :=
  mul_pos S.δp (good S.Bp.le S.B1 (hf.trans S.V1.le))

theorem common {f : ℝ} (hf : f ≤ S.V) : S.joint f ≤ S.basic f := by
  have he := mul_le_mul_of_nonneg_left (S.adjust.trans S.mixed) (S.γp hf).le
  rw [basic,joint,← S.ℓ_value]
  unfold γ at *
  linarith only [he,S.initial]

theorem one_pair (f u : ℝ) :
    S.p - S.γ f * S.hatP - S.B * (u * S.V * (1 + S.p) / (1 + S.B * S.p)) = S.B * S.cp f u := by
  rw [cp,hatP,γ,δ]
  have hp := S.upos
  generalize S.B = b, S.p = p, S.V = v at hp ⊢
  have hq : 0 < 1+p*b := by rwa [mul_comm p b]
  field_simp [hp.ne',hq.ne']
  ring

theorem identity_cost (f u : ℝ) :
    S.joint f = S.B * S.core f u + S.B * (S.m * u * S.V * (1 + S.p) / (1 + S.B * S.p)) := by
  have h₀ : S.γ f * (2 / S.δ) = 2 * (1 - S.B * f) := by
    rw [γ]
    have hp := S.δp
    generalize S.δ = d at hp ⊢
    field_simp
  have hx (x : ℝ) : S.B * S.cost f x = x - S.γ f * hat S.B x :=
    mul_div_cancel₀ _ S.Bp.ne'
  have hc : S.B * S.ce f = S.e - S.γ f * S.eb := mul_div_cancel₀ _ S.Bp.ne'
  have he := S.second_rate
  rw [mul_div_assoc] at he
  change S.eRate S.b = S.eb + 2 / S.δ + 2 * hat S.B S.V + hat S.B S.K + hat S.B S.J -
    hat S.B S.L₁ + hat S.B S.Z + hat S.B S.N + hat S.B S.R₁ at he
  rw [joint,S.e₀,he,bound,hatY,core,highSide]
  linear_combination -h₀ - hc - 2 * hx S.V - hx S.K - hx S.J + hx S.L₁ - hx S.Z -
    hx S.N - hx S.R₁ + (1 - S.m) * 2 * hx S.y + S.m * S.one_pair f u

theorem joint_neg {f : ℝ} (h : f ≤ S.F) (hv : f ≤ S.V) :
    S.core f S.t < S.A₀ * (S.M / S.B) := by
  have he := S.necessary h
  rw [charge] at he
  have hu := (div_le_div_of_nonneg_right (S.common hv) S.Bp.le)
  rw [S.identity_cost f S.t,← mul_add,mul_div_cancel_left₀ _ S.Bp.ne'] at hu
  linarith only [he,hu]

end Site

end
end SPR.N9.Billing

