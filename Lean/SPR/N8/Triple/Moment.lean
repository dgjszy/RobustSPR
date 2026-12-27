import Mathlib.Tactic

/-!
# Elementary product bounds for three positive ratios
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

variable {x y z : ℝ}

theorem below (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    1 - (x + y + z) ≤ 1 / ((1 + x) * (1 + y) * (1 + z)) := by
  rw [le_div_iff₀ (by positivity)]
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem above (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (1 + x) * (1 + y) * (1 + z) ≤ (1 + (x + y + z) / 3) ^ 3 := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hq := add_pos_of_pos_of_nonneg zero_lt_one hy
  have hr := add_pos_of_pos_of_nonneg zero_lt_one hz
  let a := 1+x
  let b := 1+y
  let c := 1+z
  have ha : 0 ≤ a := hp.le
  have hb : 0 ≤ b := hq.le
  have hc : 0 ≤ c := hr.le
  have hh : 27*a*b*c ≤ (a+b+c)^3 := by
    linarith only [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)),
      mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c)),
      mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)),
      mul_nonneg ha (sq_nonneg (b-c)),mul_nonneg hb (sq_nonneg (a-c)),
      mul_nonneg hc (sq_nonneg (a-b))]
  dsimp [a,b,c] at hh
  linarith only [hh]

end
end SPR.N8.Triple
