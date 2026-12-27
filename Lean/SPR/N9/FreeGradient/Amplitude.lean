import SPR.N9.FreeGradient.Eps
import SPR.N9.FreeGradient.Angle

/-!
# A common lower bound for the amplitude times the seventh loss
-/

noncomputable section
namespace SPR.N9.FreeGradient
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

def amp0 (p : Gaps) (y : Prices) :=
  hi y.Vs (divD (mulD (y.V - scale) p.s) (scale - p.s))

theorem amplitude (u : Second p t) (w : Fifth y t) : val (amp0 p y) ≤ t.amp := by
  have hp := t.mass_room
  have hl := diff_lower w.V unit.ge (by linarith only [hp,t.r₁p])
  refine lower_hi (w.Vs.trans t.amp_scale.le) ((ratio_lower (prod_lower hl u.s)
    (diff_upper unit.ge u.s) (sub_pos.mpr t.so)).trans ?_)
  rw [← div_mul_eq_mul_div]
  exact t.amp_room

theorem seventh_loss (h : Fits v t) (r : First f t) (d : Fourth j t) :
    val (divD scale (scale - f.t) - eps v j f.t f.e) ≤ 1 / (1 - t.T) - t.ey := by
  refine diff_lower (ratio_lower unit.le (diff_upper unit.ge r.t0) (sub_pos.mpr t.to_one))
    (ey_up h r d) ?_
  exact t.ey_le.trans ((one_le_div (sub_pos.mpr t.to_one)).mpr (sub_le_self _ t.tp.le))

theorem seventh_g (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) (w : Fifth y t) :
    val (slope v f p a j y).gs ≤ t.g := by
  have hh := addL unit.le (prod_lower (angle_floor h r b) (diff_lower u.s b.T t.ts.le))
  have hg := prod_lower (prod_lower (amplitude u w) (seventh_loss h r d)) hh
  rw [mul_assoc] at hg
  exact hg.trans t.g_floor.le

theorem gain_low {x : ℕ} (hx : val x ≤ t.r) : val (FreeCalc.gain x) ≤ t.gain :=
  (ratio_lower hx (diff_upper unit.ge hx) (sub_pos.mpr t.ro)).trans_eq t.gain_eq.symm


end SPR.N9.FreeGradient
end
