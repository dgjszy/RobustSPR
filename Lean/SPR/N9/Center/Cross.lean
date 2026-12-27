import SPR.N9.Windows.Signs
import SPR.N9.Mirror.Close

/-!
# An adjacent endpoint which stays negative

The upper endpoint changes sign, whereas both lower readings are
strictly negative. This compares the width with the lower endpoint
in absolute value at the two positions.
-/

namespace SPR.N9.Center

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {x y : ℝ}

theorem cross (h : Reference K b) (o : Bool) (hx : 0 < x) (hy : 0 < y)
    (hp : (edge K o true).eval x < 0) (hq : 0 < (edge K o true).eval y)
    (ht : (edge K o false).eval y < 0) :
    growth x y (edge K o false) < growth x y (width K o) := by
  have ha := width_pos h o hx
  have hb := width_pos h o hy
  have hs := (h.edge_lt o hx).trans hp
  have he : (width K o).eval x < -(edge K o false).eval x := by
    rw [width,eval_sub]
    linarith
  have hf : -(edge K o false).eval y < (width K o).eval y := by
    rw [width,eval_sub]
    linarith
  rw [growth,← change_neg]
  exact change_lt (neg_pos.mpr hs) (neg_pos.mpr ht) ha hb
    ((mul_lt_mul_of_pos_right hf ha).trans (mul_lt_mul_of_pos_left he hb))

theorem decline (h : Reference K b) (o : Bool) (hx : 0 < x) (hy : 0 < y)
    (hp : 0 < (edge K o true).eval x) (hq : (edge K o true).eval y < 0)
    (ht : (edge K o false).eval x < 0) :
    growth x y (width K o) < growth x y (edge K o false) := by
  have hh := cross h o hy hx hq hp ht
  unfold growth changeLog at *
  linarith only [hh]

end SPR.N9.Center
