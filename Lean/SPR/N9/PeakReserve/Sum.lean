import SPR.N9.PeakReserve.Square
import SPR.N9.PeakPrice.Corrected

/-!
# Both high-pair remainders in the sum inequality

The actual low chord slope is kept in the cross product, then
replaced by a bound in terms of the two physical low shifts.
-/

noncomputable section
namespace SPR.N9.PeakReserve
open Secant Chord9

variable {L I h m x y g j a b : ℝ}

theorem high (hx : 0 < x) (hxy : x < y) (h₁ : h * x < 1) (h₂ : h * y < 1)
    (hl : L < h) (hi : I < h) (hm : m < h)
    (hd : pair L I h y * (1 - m * x) < pair L I h x * (1 - m * y)) :
    h + m + ((h - L) * (h - I)) * (x / (1 - h * x) + y / (1 - h * y)) < L + I := by
  have hx' := sub_pos.mpr h₁
  have hy' := sub_pos.mpr h₂
  have hz := mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hi))
    (mul_pos (mul_pos hx (hx.trans hxy)) (sub_pos.mpr hm))
  rw [pair,pair,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff₀ hy' hx'] at hd
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hxy).le
  apply lt_of_mul_lt_mul_left _ (mul_pos hx' hy').le
  have he : (1 - h * x) * (1 - h * y) * (x / (1 - h * x) + y / (1 - h * y)) =
      x + y - 2 * h * x * y := by
    field_simp
    ring
  linarith only [hd,mul_pos (sub_pos.mpr hxy) hz,
    congrArg (fun t : ℝ => (y - x) * ((h - L) * (h - I)) * t) he]

theorem low (hx : 0 < x) (hxy : x < y) (hg : Good y g) (hj : Good y j)
    (ha : 0 < a) (ha' : a < g) (hb₀ : 0 < b) (hb : b < j) :
    a + b - a * b * (x + y) < mix x y g j := by
  have hp := PeakPrice.mix_cost hx hxy hg hj
  have hn := mul_lt_mul_of_pos_right ha' (mul_pos (hj.before hxy) hj.right)
  rcases le_total (a * (x + y)) 1 with h | h
  · linarith only [hp,hn,mul_nonneg (sub_pos.mpr hb).le (sub_nonneg.mpr h),
      mul_pos (mul_pos ha (mul_pos hx (hx.trans hxy))) (mul_pos hj.pos hj.pos)]
  · linarith only [ha',mix_left hx hxy hg hj,mul_nonneg hb₀.le (sub_nonneg.mpr h)]

theorem sum (hx : 0 < x) (hxy : x < y) (hp : 0 < h) (h₂ : h * y < 1)
    (hl : L < h) (hi : I < h) (hm : m < h)
    (ha : 0 < a) (hb : 0 < b)
    (hv : a + b - a * b * (x + y) < m)
    (hd : pair L I h y * (1 - m * x) < pair L I h x * (1 - m * y)) :
    h * (h + a + b - L - I) < 2 * cost (a * b) ((h - L) * (h - I)) := by
  have h₁ := (mul_lt_mul_of_pos_left hxy hp).trans h₂
  have hk := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hi)
  have ht := high hx hxy h₁ h₂ hl hi hm hd
  have hs (t : ℝ) (ht : 0 < t) (hu : h * t < 1) :
      h * (a * b * t - (h - L) * (h - I) * (t / (1 - h * t))) ≤
        cost (a * b) ((h - L) * (h - I)) := by
    refine le_trans (le_of_eq ?_) (square (mul_pos hp ht).le hu (mul_pos ha hb).le hk.le)
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ring
  linarith only [mul_lt_mul_of_pos_left ht hp,mul_lt_mul_of_pos_left hv hp,
    hs x hx h₁,hs y (hx.trans hxy) h₂]

end SPR.N9.PeakReserve
end
