import SPR.N8.ThreePairs.Ratios

/-!
# Comparing the distance factors along the middle chord

To the left and right of the open chord the root-distance ratio increases.
Inside the chord it decreases. All comparisons below are non-strict;
strictness is supplied separately by the actual two corner spectra.
-/

namespace SPR.N8.Chord

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {x y a b : ℝ}

theorem dist_nonneg (x y z : ℝ) : 0 ≤ dist x y z := div_nonneg (abs_nonneg _) (abs_nonneg _)

theorem left (h : x < y) (hab : a ≤ b) (hb : b < x) : dist x y a ≤ dist x y b := by
  have h₁ := sub_pos.mpr (hab.trans_lt hb)
  have h₂ := sub_pos.mpr hb
  rw [dist,dist,abs_of_pos h₁,abs_of_pos h₂,abs_of_pos (sub_pos.mpr ((hab.trans_lt hb).trans h)),
    abs_of_pos (sub_pos.mpr (hb.trans h)),div_le_div_iff₀ h₁ h₂]
  linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hab)]

theorem right (h : x < y) (ha : y < a) (hab : a ≤ b) : dist x y a ≤ dist x y b := by
  have h₁ := sub_pos.mpr (h.trans ha)
  have h₂ := sub_pos.mpr ((h.trans ha).trans_le hab)
  simp only [dist, abs_sub_comm y, abs_sub_comm x]
  rw [abs_of_pos h₁,abs_of_pos h₂,abs_of_pos (sub_pos.mpr ha),
    abs_of_pos (sub_pos.mpr (ha.trans_le hab)),div_le_div_iff₀ h₁ h₂]
  linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hab)]

theorem inside (ha : x < a) (hab : a ≤ b) (hb : b < y) : dist x y b ≤ dist x y a := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr (ha.trans_le hab)
  simp only [dist, abs_sub_comm x]
  rw [abs_of_pos h₁,abs_of_pos h₂,abs_of_pos (sub_pos.mpr hb),
    abs_of_pos (sub_pos.mpr (hab.trans_lt hb)),div_le_div_iff₀ h₂ h₁]
  linarith only [mul_nonneg (sub_nonneg.mpr (ha.trans (hab.trans_lt hb)).le) (sub_nonneg.mpr hab)]

theorem outside (h : x < y) (ha : a < x) (hb : y < b) : dist x y b ≤ dist x y a := by
  apply le_trans (b := (1 : ℝ))
  · rw [dist,abs_sub_comm y,abs_sub_comm x,abs_of_pos (sub_pos.mpr hb),
      abs_of_pos (sub_pos.mpr (h.trans hb)),div_le_one (sub_pos.mpr (h.trans hb))]
    linarith
  · rw [dist,abs_of_pos (sub_pos.mpr ha),abs_of_pos (sub_pos.mpr (ha.trans h)),
      one_le_div (sub_pos.mpr ha)]
    linarith

/-- The endpoint positions actually needed for the ten factors. -/
structure Order {K : Box 8} (W : Witness K) (d : Bool) (u v x y w c₁ c₂ c₃ : ℝ) : Prop where
  uv : u < v
  vx : v < x
  xy : x < y
  first : W.band d 0 true < u
  second : W.band d 2 true < v
  left_middle : x < W.band d 2 false
  right_middle : W.band d 3 true < y
  third : W.band d 4 true < w
  y_third : y < W.band d 4 false
  before : c₁ < u
  after : y < c₂
  cap : c₂ ≤ W.band d 4 false
  later : c₂ < c₃
  tail : c₃ < w

/-- Interlacing pairs all ten nonconstant factors in the same direction. -/
theorem product_three {K : Box 8} {W : Witness K} {d : Bool} {u v w c₁ c₂ c₃ : ℝ}
    (h : Order W d u v x y w c₁ c₂ c₃) {P : ℝ[X]} (hp : P ≠ 0) (hd : P.natDegree ≤ 3)
    (h₁ : P.eval c₁ = 0) (h₂ : P.eval c₂ = 0) (h₃ : P.eval c₃ = 0) :
    ratio x y P * ratio x y (H K d true) * ratio x y (E K d true) ≤
      (dist x y u)^2 * (dist x y v)^2 * (dist x y c₃ * dist x y (W.band d 4 true) *
        dist x y (W.band d 5 true)) *
        ratio x y (E K d false) := by
  have h₁₂ := h.before.trans (h.uv.trans (h.vx.trans (h.xy.trans h.after)))
  rw [ratio_triple hp hd h₁₂ h.later h₁ h₂ h₃, W.ratio_odd, W.ratio_even, W.ratio_even]
  let B := W.band d
  have h₀ : B 0 false < B 0 true := W.band_lt d (by decide)
  have h₁' : B 1 true < B 2 true := W.band_lt d (by decide)
  have h₂' : B 2 false < B 3 true := W.band_lt d (by decide)
  have h₃' : B 4 false < B 4 true := W.band_lt d (by decide)
  have h₄' : B 4 true < B 5 true := W.band_lt d (by decide)
  have h₅' : B 5 true < B 6 true := W.band_lt d (by decide)
  have h₆' : B 6 true < B 6 false := W.band_lt d (by decide)
  let f := dist x y
  have f₁ := left h.xy h.before.le (h.uv.trans h.vx)
  have f₂ := left h.xy h.first.le (h.uv.trans h.vx)
  have f₃ := left h.xy (h₁'.trans h.second).le h.vx
  have f₄ := left h.xy h.second.le h.vx
  have f₇ : (1 : ℝ) ≤ f (B 0 false) := by
    have hl := h₀.trans (h.first.trans (h.uv.trans h.vx))
    rw [show f (B 0 false) = |y-B 0 false| / |x-B 0 false| from rfl,
      abs_of_pos (sub_pos.mpr (hl.trans h.xy)),abs_of_pos (sub_pos.mpr hl),
      one_le_div (sub_pos.mpr hl)]
    exact sub_le_sub_right h.xy.le _
  have f₈ := inside h.left_middle h₂'.le h.right_middle
  have f₉ := right h.xy h.after h.cap
  have f₁₀ := right h.xy (h.y_third.trans (h₃'.trans (h₄'.trans h₅'))) h₆'.le
  have f₇' := le_mul_of_one_le_right (dist_nonneg x y (B 5 true)) f₇
  have hmul : f c₁ * f (B 0 true) * (f (B 1 true) * f (B 2 true)) *
      (f c₃ * f (B 4 true)) * (f (B 5 true) * f (B 3 true) * f c₂ * f (B 6 true)) ≤
      f u * f u * (f v * f v) * (f c₃ * f (B 4 true)) *
      ((f (B 5 true) * f (B 0 false)) * f (B 2 false) * f (B 4 false) * f (B 6 false)) := by
    gcongr 4
    all_goals first | assumption | unfold f dist; positivity
  dsimp only [f,B] at hmul
  simp only [pow_two]
  convert hmul using 1 <;> ring

/-- The earlier two-factor version follows by dropping the last root. -/
theorem product {K : Box 8} {W : Witness K} {d : Bool} {u v w c₁ c₂ c₃ : ℝ}
    (h : Order W d u v x y w c₁ c₂ c₃) {P : ℝ[X]} (hp : P ≠ 0) (hd : P.natDegree ≤ 3)
    (h₁ : P.eval c₁ = 0) (h₂ : P.eval c₂ = 0) (h₃ : P.eval c₃ = 0) :
    ratio x y P * ratio x y (H K d true) * ratio x y (E K d true) ≤
      (dist x y u)^2 * (dist x y v)^2 * (dist x y c₃ * dist x y (W.band d 4 true)) *
        ratio x y (E K d false) := by
  have hh := product_three h hp hd h₁ h₂ h₃
  have hn : y < W.band d 5 true := h.y_third.trans (W.band_lt d (by decide))
  have he : dist x y (W.band d 5 true) ≤ 1 := by
    rw [dist,abs_sub_comm y,abs_sub_comm x,abs_of_pos (sub_pos.mpr hn),
      abs_of_pos (sub_pos.mpr (h.xy.trans hn)),div_le_one (sub_pos.mpr (h.xy.trans hn))]
    exact sub_le_sub_left h.xy.le _
  have ht := dist_nonneg x y c₃
  have ht' := dist_nonneg x y (W.band d 4 true)
  have hr : 0 ≤ ratio x y (E K d false) := by unfold ratio; positivity
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) he) (by positivity)) hr)

end
end SPR.N8.Chord
