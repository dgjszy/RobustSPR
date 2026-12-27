import Mathlib.Tactic

/-!
# The polar loss from a strict ratio of distances

When e > A the ratio of the two quadratic values increases with the
projected centre. The endpoint m = e gives two real squares.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

def dist (m e x : ℝ) := x^2-2*m*x+e^2

private theorem squeeze {a b e m : ℝ} (hb : 0 < b) (ha : b < a) (he : a < e)
    (hm : m ≤ e) :
    dist m e b * (e - a) ^ 2 ≤ dist m e a * (e - b) ^ 2 := by
  have hp := hb.trans ha
  have h : a*b ≤ e^2 := by
    rw [sq]
    exact mul_le_mul he.le (ha.trans he).le hb.le (hp.trans he).le
  unfold dist
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ha.le))
    (sub_nonneg.mpr h)]

private theorem average {x y g : ℝ} (hx : 0 < x) (hy : 0 < y) (hg : 0 ≤ g) :
    x * y * (x + y + 2 * g) ^ 2 ≤ (x + g) * (y + g) * (x + y) ^ 2 := by
  linarith only [mul_nonneg (mul_nonneg hg (show 0 ≤ x+y+g by positivity)) (sq_nonneg (x-y))]

set_option maxHeartbeats 650000 in
-- Clear the two common positive factors of the distance comparison.
theorem stretch {A B e m o u : ℝ} (hb : 0 < B) (ha : B < A) (ho : A < o)
    (ht : o < 1) (hu : 0 < u) (hm : m ≤ e) (hd : 0 < dist m e A)
    (hh : dist m e A * (o - B) ^ 2 * (u + A) * (1 - B) <
      dist m e B * (o - A) ^ 2 * (u + B) * (1 - A)) :
    2 * (o - A) * (o - B) ≤ (o - e) * (1 + u + 2 * o - (A + B)) := by
  have hp := hb.trans ha
  have hv := sub_pos.mpr (ho.trans ht)
  have hk := sub_pos.mpr ho
  have hj := sub_pos.mpr (ha.trans ho)
  rcases le_or_gt e A with h|h
  · have hx : 2*(o-B) ≤ 1+u+2*o-(A+B) := by linarith only [hv,hb,hu]
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul (sub_le_sub_left h _) (by linarith only [hx]) (by positivity)
      (by linarith only [hk,h])
  let t := 1+u-(A-B)
  have ht₁ : 0 < t := by unfold t; linarith only [hv,hb,hu]
  have he : 0 < e-A := sub_pos.mpr h
  have hm' : (u+B)*(1-A)*(1+u+(A-B))^2 ≤ (u+A)*(1-B)*t^2 := by
    convert average (x := u+B) (y := 1-A) (by positivity) hv (sub_nonneg.mpr ha.le) using 1 <;>
      ring
  have h₁ := mul_lt_mul_of_pos_right hh (mul_pos (sq_pos_of_pos he) (sq_pos_of_pos ht₁))
  have h₂ := mul_le_mul_of_nonneg_left hm'
    (show 0 ≤ dist m e A*(o-B)^2*(e-A)^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (squeeze hb ha h hm)
    (show 0 ≤ (o-A)^2*(u+B)*(1-A)*t^2 by positivity)
  have hx : (e-A)*(o-B)*(1+u+(A-B)) < (e-B)*(o-A)*t := by
    apply lt_of_pow_lt_pow_left₀ 2
      (show 0 ≤ (e-B)*(o-A)*t by have := sub_pos.mpr (ha.trans h); positivity)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ dist m e A*(u+B)*(1-A) by positivity)
    linarith only [h₁,h₂,h₃]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ha)
  unfold t at hx
  linarith only [hx]

end
end SPR.N8.Vertical
