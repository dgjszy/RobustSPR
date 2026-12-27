import SPR.N9.RetainPole.Tilt
import SPR.N9.RetainPole.Scale
import SPR.N9.KeptRoot.Turn

/-!
# One fourth-band inequality retaining the last weak pole

No third true root or earlier fourth-band contact remains. The second
lower odd root may be bounded using only the six available positions.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Terminal Terminal.Frame GapCost GapRatio RetainPole ProjectedGap
variable (C : Layout) {e q₀ : ℝ}

/-- The normalized cost of moving from the unknown earlier contact to v. -/
def lastRate := rate C.s C.v C.j C.l

def adjustedGap := C.d - C.v - C.lastRate * ((C.h - C.v) * (C.x - C.v))

theorem pole_turn (he : e < C.v) (hc : C.ξ ≤ e) :
    angle C.r C.s C.c C.v e * ((C.h - C.v) * (C.x - C.v)) <
      rebate (C.adjustedGap * (C.d - C.s)) ((C.h - C.d) * (C.x - C.d)) := by
  have hu := C.ui.trans (C.iK.trans C.Kv)
  have hs := C.su.trans hu
  have hr := C.early_order.1.trans C.left_s.1
  have ht := C.xk.trans C.kh
  have hj := C.vd.trans C.dj
  have hl := C.jp.trans (C.pN.trans (C.Nδ.trans (C.δq.trans C.ql)))
  have hv := C.vd.trans C.dx
  rcases lt_or_ge (angle C.r C.s C.c C.v e) 0 with hn|hn
  · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos hn
      (mul_pos (sub_pos.mpr (hv.trans ht)) (sub_pos.mpr hv))) (sq_nonneg _)
  have ha := lower_angle (c := C.c) hr hs he hc
  rw [angle_eq C.early_order.1 C.left_s.1 hs C.left_s.2] at ha
  have hi := (mul_le_mul_of_nonneg_left ha (sub_pos.mpr hu).le).trans_lt
    (inverse C.early_order.1 C.left_s.1 C.early_order.2 C.left_s.2 C.su hu)
  have hp := gain_pos hr C.left_s.1 C.left_s.2 C.su
  have he' := tilt C.su hu hj hl hp C.pairCost_pos hn hi C.fall_with_pole
  exact slope_bound C.su hu C.vd C.dx ht (C.xk.trans C.kY)
    (rate_pos hs hj hl).le hn he'

/-- Project all true root data out of the test, in both physical readings. -/
theorem last_turn (hx : C.x - C.z < q₀) (hq : q₀ ≤ C.q - C.z)
    (he : C.keptCap q₀ < C.v) :
    angle C.r C.s C.c C.v (C.keptCap q₀) * ((C.h - C.v) * (C.x - C.v)) <
      rebate (C.adjustedGap * (C.d - C.s)) ((C.h - C.d) * (C.x - C.d)) :=
  C.pole_turn he (C.kept_bound hx hq).le

end
end SPR.N9.FreePin.Layout
