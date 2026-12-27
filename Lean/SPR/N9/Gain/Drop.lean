import Mathlib.Tactic

/-!
# Pair the two late factors across a common pole
-/

namespace SPR.N9.Gain

open Polynomial

noncomputable section


/-- A quotient by the root between the two factors. -/
def pair (h l y t : ℝ) := (h - t) * (l - t) / (y - t)

variable {h l y c d : ℝ}

theorem decompose (hy : c < y) (h l : ℝ) :
    pair h l y c = h - c + (l - y) - (y - h) * (l - y) / (y - c) := by
  have := sub_pos.mpr hy
  unfold pair
  field_simp
  ring

theorem drop (hh : h < y) (hl : y < l) (hd : c < d) (hy : d < y) :
    pair h l y d < pair h l y c - (d - c) := by
  rw [decompose hy,decompose (hd.trans hy)]
  linarith only [div_lt_div_of_pos_left (mul_pos (sub_pos.mpr hh) (sub_pos.mpr hl))
    (sub_pos.mpr hy) (sub_lt_sub_left hd y)]

theorem pair_pos (hc : c < h) (hh : h < y) (hl : y < l) : 0 < pair h l y c :=
  div_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr (hc.trans (hh.trans hl))))
    (sub_pos.mpr (hc.trans hh))

/-- The two positive quotients each decrease by more than D. -/
structure Crossing (A B a b W D : ℝ) : Prop where
  dp : 0 < D
  gap : D < W
  ap : 0 < a
  bp : 0 < b
  x : a < A - D
  y : b < B - D
  rise : A * B / W < a * b / (W - D)

namespace Crossing

variable {A B a b W D : ℝ} (F : Crossing A B a b W D)
include F

theorem left : W < A := by
  have hp := F.dp.trans F.gap
  have ht : 0 < B := by linarith only [F.bp,F.y,F.dp]
  have he := F.rise
  rw [div_lt_div_iff₀ hp (sub_pos.mpr F.gap)] at he
  have ha : A*B*(W-D) < (A-D)*B*W := he.trans (mul_lt_mul_of_pos_right
    ((mul_lt_mul_of_pos_right F.x F.bp).trans (mul_lt_mul_of_pos_left
      (show b < B by linarith only [F.y,F.dp]) (F.ap.trans F.x))) hp)
  exact (mul_lt_mul_iff_right₀ (mul_pos F.dp ht)).mp (by linarith only [ha])

theorem right : W < B :=
  left (A := B) (B := A) (a := b) (b := a) (W := W) (D := D)
    ⟨F.dp,F.gap,F.bp,F.ap,F.y,F.x,by simpa only [mul_comm] using F.rise⟩

theorem product : W * (W-D) < (A-W) * (B-W) := by
  have hp := F.dp.trans F.gap
  have he := F.rise
  rw [div_lt_div_iff₀ hp (sub_pos.mpr F.gap)] at he
  have ha : A*B*(W-D) < (A-D)*(B-D)*W :=
    he.trans (mul_lt_mul_of_pos_right
      ((mul_lt_mul_of_pos_right F.x F.bp).trans (mul_lt_mul_of_pos_left F.y (F.ap.trans F.x))) hp)
  apply (mul_lt_mul_iff_right₀ F.dp).mp
  linarith only [ha]

theorem gain : (W + Real.sqrt (W * (W-D))) ^ 2 < A * B := by
  have hp := F.dp.trans F.gap
  have hs := Real.sq_sqrt (mul_pos hp (sub_pos.mpr F.gap)).le
  have ht : 2 * Real.sqrt (W*(W-D)) < (A-W) + (B-W) := by
    apply lt_of_pow_lt_pow_left₀ (n := 2) (add_pos (sub_pos.mpr F.left) (sub_pos.mpr F.right)).le
    linarith only [hs,F.product,sq_nonneg (A-B)]
  linarith only [hs,F.product,mul_lt_mul_of_pos_left ht hp]

end Crossing

end
end SPR.N9.Gain

