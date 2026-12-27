import SPR.N9.FreeRates.Discount

/-!
# The common lower price obtained by multiplying three nonnegative factors
-/

noncomputable section
namespace SPR.N9.FreeRates
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}

theorem floor_lower (h : Fits v t) (r : First f t) (u : Second p t)
    (b : Third a t) (d : Fourth j t) :
    val (prices v f p a j).bp ≤ t.floor := by
  have hx : t.ν * t.Q / t.q ≤ 1 := by
    rw [div_le_one t.qp,t.q_eq]
    linarith only [mul_lt_of_lt_one_left t.Qp t.νo]
  have ha := diff_lower unit.le (nu_ratio h d) hx
  have hb := addL unit.le (ratio_lower d.delta (t.q_eq.trans_le (addU unit.ge h.Q)) t.qp)
  have hh := prod_lower (prod_lower (discount h r u b d) ha) hb
  rw [t.floor_eq,mul_comm ( _ * (1 + t.Δ / t.q)),← mul_assoc]
  exact hh


end SPR.N9.FreeRates
end
