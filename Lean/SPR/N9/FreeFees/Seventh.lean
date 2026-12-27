import SPR.N9.FreeFees.Cost

/-!
# The budget maintains both strict tests including the next required mass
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

structure Seventh (c : Budget) (t : FreeUnit.Chart) : Prop where
  jm : t.J ≤ val c.jm
  base : val c.base ≤ t.α * t.heightRatio
  seed : t.Q * val c.seed ≤ t.cost * (t.Q + t.r)
  hc : val c.hc ≤ t.cost
  pr : val c.pr ≤ t.price * t.risk
  err : val c.err ≤ t.debit
  need : val c.need < t.μ

theorem seventh (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) (hl : t.L ≤ val H) : Seventh (budget v f p a j H) t := by
  have he := head_low h r u b d hl
  have hp := price_low j H h r u b
  have hd := sub_pos.mpr (price_lt t)
  have hn := (ratio_lower he (diff_upper unit.ge hp) hd).trans_lt
    ((div_lt_iff₀ hd).mpr (cost_lt t))
  exact ⟨J_upper b u,principal_low r d hl,seed_cost r u b d hl,he,hp,
    addL (ratio_lower he d.mass t.μp) hp,hi_strict h.need hn⟩

theorem pass_seventh (d : Fourth j t) (q : Seventh c t) : passBudget j c = true := by
  rw [passBudget,Bool.and_eq_true]
  exact ⟨below_one (q.err.trans_lt t.debit_one),strict q.need d.mass⟩

theorem upper_balance (d : Fourth j t) (q : Seventh c t) :
    t.μ * (1 - t.price * t.risk) ≤ val (mulU j.mass (scale - c.pr)) :=
  prod_upper d.mass (diff_upper unit.ge q.pr) (sub_nonneg.mpr (price_lt t).le)


end SPR.N9.FreeFees
end
