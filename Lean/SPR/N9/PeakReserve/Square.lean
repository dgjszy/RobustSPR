import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# A square-difference bound for the loss at a pole

The same one-variable maximum will bound the inverse gain deficit
and both terms in an estimate of the high-root sum.
-/

noncomputable section
namespace SPR.N9.PeakReserve

def cost (u v : ℝ) := (max 0 (Real.sqrt u - Real.sqrt v)) ^ 2

variable {x y u v h μ : ℝ}

theorem nonneg (u v : ℝ) : 0 ≤ cost u v := sq_nonneg _

theorem mono (h : u ≤ x) (k : y ≤ v) : cost u v ≤ cost x y :=
  pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
    (sub_le_sub (Real.sqrt_le_sqrt h) (Real.sqrt_le_sqrt k))) 2

theorem square (hx : 0 ≤ x) (ht : x < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    x * (u - v / (1 - x)) ≤ cost u v := by
  have hd := sub_pos.mpr ht
  rcases le_total u v with hh | hh
  · have he : u ≤ v / (1 - x) := by
      rw [le_div_iff₀ hd]
      linarith only [hh,mul_nonneg hu hx]
    exact (mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr he)).trans (nonneg _ _)
  rw [cost,max_eq_right (sub_nonneg.mpr (Real.sqrt_le_sqrt hh))]
  have hm := sq_nonneg (Real.sqrt u * (1 - x) - Real.sqrt v)
  apply le_of_mul_le_mul_right _ hd
  have ha : v / (1 - x) * (1 - x) = v := div_mul_cancel₀ _ hd.ne'
  linarith only [hm,congrArg (fun t : ℝ => t * x) ha,Real.sq_sqrt hu,Real.sq_sqrt hv,
    congrArg (fun t : ℝ => t * x) (Real.sq_sqrt hu),
    congrArg (fun t : ℝ => t * x) (Real.sq_sqrt hv),
    congrArg (fun t : ℝ => t * x^2) (Real.sq_sqrt hu)]

theorem gain (hx : 0 < x) (hy : x < y) (hh : 0 < h) (ht : h * y < 1)
    (hu : 0 < u) (hk : u < h * h) (hv : 0 < v) (hp : 0 < μ)
    (hc : 1 - u * x * y < μ * (1 - x * y * v / ((1 - h * x) * (1 - h * y)))) :
    (1 - μ) * h^2 < cost u v := by
  rcases lt_or_ge 1 μ with hm | hm
  · exact (mul_neg_of_neg_of_pos (sub_neg.mpr hm) (sq_pos_of_pos hh)).trans_le (nonneg _ _)
  have hy' := hx.trans hy
  have hx' := (mul_lt_mul_of_pos_left hy hh).trans ht
  have hd := mul_pos (sub_pos.mpr hx') (sub_pos.mpr ht)
  have he := div_pos (mul_pos (mul_pos hx hy') hv) hd
  have ha : 1 - h * x < μ := by
    linarith only [hc,mul_pos hp he,mul_lt_mul_of_pos_right hk (mul_pos hx hy'),
      mul_lt_mul_of_pos_left ht (mul_pos hh hx)]
  have hb := mul_lt_mul_of_pos_right ha he
  have hc' : 1 - μ < x * y * (u - v / (1 - h * y)) := by
    have h₁ : (1 - h * x) * (x * y * v / ((1 - h * x) * (1 - h * y))) =
        x * y * (v / (1 - h * y)) := by
      field_simp [(sub_pos.mpr hx').ne',(sub_pos.mpr ht).ne']
    linarith only [hc,hb,h₁]
  have hs := pos_of_mul_pos_right ((sub_nonneg.mpr hm).trans_lt hc') (mul_pos hx hy').le
  have hf := mul_lt_of_lt_one_left (mul_pos (mul_pos hh hy') hs) hx'
  linarith only [mul_lt_mul_of_pos_right hc' (sq_pos_of_pos hh),hf,
    square (mul_pos hh hy').le ht hu.le hv.le]

end SPR.N9.PeakReserve
end
