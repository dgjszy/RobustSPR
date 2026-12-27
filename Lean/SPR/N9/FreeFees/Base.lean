import SPR.N9.FreeFees.Seed
import SPR.N9.FreeFees.Price

/-!
# The two estimates at opposite Q endpoints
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

theorem seed_cost (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) (hl : t.L ≤ val H) :
    t.Q * val (seed f p a j H) ≤ t.cost * (t.Q + t.r) := by
  rw [t.cost_exact]
  refine (mul_le_mul_of_nonneg_left (seed_low r u b d hl) t.Qp.le).trans_eq ?_
  ring

theorem seed_est (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) (hl : t.L ≤ val H) :
    val (divD (mulD v.q (seed f p a j H)) (v.q + v.rh)) ≤ t.cost := by
  have he := seed_cost r u b d hl
  have hp := add_pos_of_nonneg_of_pos (nn v.q) t.rp
  refine (ratio_lower (prod_lower le_rfl le_rfl) (addU le_rfl h.rh) hp).trans ?_
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ t.Qp
  linarith only [mul_le_mul_of_nonneg_left he (nn v.q),
    mul_le_mul_of_nonneg_left h.q (mul_pos t.cost_pos t.rp).le]

theorem inverse_J (t : FreeUnit.Chart) : t.r ≤ 1 / t.J :=
  t.ro.le.trans ((one_le_div t.Jp).mpr (t.JP.trans t.Po).le)

theorem principal_cost (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) (hl : t.L ≤ val H) :
    val (mulD (principal f j H)
      (divD (v.Q + divD scale (upperJ a p)) (v.Q + v.rh))) ≤ t.cost := by
  have hp := add_pos_of_nonneg_of_pos (nn v.Q) t.rp
  have hh := ratio_lower (addL (le_refl (val v.Q))
    (ratio_lower unit.le (J_upper b u) t.Jp)) (addU le_rfl h.rh) hp
  have he : (val v.Q + 1 / t.J) / (val v.Q + t.r) ≤ t.multiplier := by
    apply le_of_mul_le_mul_right _ (add_pos t.Qp t.rp)
    rw [t.headMultiplier_eq,div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_nonneg (sub_nonneg.mpr h.Q) (sub_nonneg.mpr (inverse_J t))]
  exact (prod_lower (principal_low r d hl) (hh.trans he)).trans_eq t.cost_eq.symm


end SPR.N9.FreeFees
end
