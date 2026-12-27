import SPR.N9.FreeFees.Base
import SPR.N9.FreeGradient.Tilt

/-!
# The common head cost satisfies all four lower estimates
-/

noncomputable section
namespace SPR.N9.FreeFees
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}
open FreeRates
variable {z : Slope}
open FreeGradient
variable {H : ℕ} {c : Budget}

theorem head_low (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) (hl : t.L ≤ val H) :
    val (budget v f p a j H).hc ≤ t.cost := by
  have he := fee_extra h r u b
  have h₁ := (prod_lower (prod_lower d.alpha (short_height r)) he).trans t.cost_extra.le
  have h₂ := (prod_lower (principal_low r d hl) he).trans t.cost_extra.le
  exact lower_hi (lower_hi h₁ h₂)
    (lower_hi (seed_est h r u b d hl) (principal_cost h r u b d hl))

theorem price_low (j : Head) (H : ℕ) (h : Fits v t) (r : First f t) (u : Second p t)
    (b : Third a t) :
    val (budget v f p a j H).pr ≤ t.price * t.risk := by
  rw [mul_comm t.price]
  exact prod_lower b.risk (fee_risk h r u b)

theorem price_pos (t : FreeUnit.Chart) : 0 < t.price * t.risk :=
  mul_pos (one_pos.trans_le t.price_ge) t.risk_pos

theorem price_lt (t : FreeUnit.Chart) : t.price * t.risk < 1 := by
  have hh := t.debit_one
  unfold FreeUnit.Chart.debit at hh
  linarith only [hh,div_pos t.cost_pos t.μp]

theorem cost_lt (t : FreeUnit.Chart) : t.cost < t.μ * (1 - t.price * t.risk) := by
  rw [mul_comm t.μ,← div_lt_iff₀ t.μp,lt_sub_iff_add_lt]
  exact t.debit_one


end SPR.N9.FreeFees
end
