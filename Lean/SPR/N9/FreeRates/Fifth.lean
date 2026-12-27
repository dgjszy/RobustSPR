import SPR.N9.FreeRates.Floor
import SPR.N9.FreeRates.Amount
import SPR.N9.FreeRates.Odd

/-!
# Both lower prices with a safe zero fallback at an unresolved gap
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

theorem penalty (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t) :
    val (if p.kd f == 0 then 0 else
      divD scale (scale + divU a.p0 (p.kd f)+
        divU (mulU a.p0 (f.N - v.x)) (mulD f.k (f.k + f.N - v.x)))) ≤ 1 / (1 + t.fee) := by
  have hp := add_pos one_pos t.fee_pos
  split
  · exact zero.le.trans (one_div_pos.mpr hp).le
  rename_i hh
  have hd := positive.mpr (Nat.pos_of_ne_zero (by simpa using hh : p.kd f ≠ 0))
  refine ratio_lower unit.le ?_ hp
  rw [FreeUnit.Chart.fee,← add_assoc]
  exact addU (addU unit.ge (ratio_upper b.p0 (diff_lower r.k u.X (xi_lt t).le) hd))
    (odd_part h r b)

structure Fifth (y : Prices) (t : FreeUnit.Chart) : Prop where
  theta : val y.theta ≤ t.θ
  V : val y.V ≤ t.mass
  Vs : val y.Vs ≤ t.S * t.mass
  bp : val y.bp ≤ t.floor
  kp : val y.kp ≤ t.reduced

theorem fifth (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) : Fifth (prices v f p a j) t := by
  have hh := floor_lower h r u b d
  refine ⟨theta_min u,amount j h r u b,amount_scaled j h r u b,hh,?_⟩
  rw [FreeUnit.Chart.reduced,← div_eq_mul_one_div]
  exact ratio_lower (prod_lower hh (penalty h r u b)) (diff_upper unit.ge h.d)
    (sub_pos.mpr t.Do)


end SPR.N9.FreeRates
end
