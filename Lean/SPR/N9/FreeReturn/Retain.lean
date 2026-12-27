import SPR.N9.FreeReturn.Lost
import SPR.N9.FreeFees.Seventh

/-!
# Both updates of the retained fraction preserve a strictly feasible point
-/

noncomputable section
namespace SPR.N9.FreeReturn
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
open FreeFees
variable {g : Advance}

theorem balance_pos (t : FreeUnit.Chart) : 0 < t.μ * (1 - t.price * t.risk) :=
  t.cost_pos.trans (cost_lt t)

theorem retain_low (h : Fits v t) (d : Fourth j t) (q : Seventh c t) :
    val (retain v j c) < t.r := by
  have hb := upper_balance d q
  have ht := (cost_lt t).trans_le hb
  have hp := t.cost_pos.trans ht
  have hh := mul_lt_mul_of_pos_right ht (add_pos t.Qp t.rp)
  refine hi_strict h.rl (hi_strict (keep_seed h.q hp (q.seed.trans_lt hh))
    (keep_base h.Q hp ?_))
  have hq := addL h.q (ratio_lower unit.le q.jm t.Jp)
  exact ((prod_lower q.base hq).trans_eq t.cost_last.symm).trans_lt hh

theorem fifth_a (r : First f t) (u : Second p t) (d : Fourth j t) (q : Seventh c t) :
    t.a < val (cap (post f.D p.kap (mulU j.mass (scale - c.pr))) c.hc) := by
  have hd := prod_upper (prod_upper r.D u.kap t.κp.le) (upper_balance d q) (balance_pos t).le
  apply cap_strict (t.head.trans t.wo)
  rw [mul_comm t.a]
  rw [mul_comm (t.D * t.κ)] at hd
  exact (mul_le_mul_of_nonneg_right q.hc t.ap.le).trans_lt (t.fifth_cost.trans_le hd)


end SPR.N9.FreeReturn
end
