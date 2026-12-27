import SPR.N9.CutPrice.Bound

/-!
# Hermite interpolation at two auxiliary pins

Dividing a quartic by one exterior linear factor leaves a cubic and one pole.
Taking the two values and two derivatives eliminates everything except
the top coefficient of the cubic and the exterior reading.
-/
namespace SPR.N9.CrossedPrice
noncomputable section
open Polynomial CutPrice

variable {M : ℝ[X]} {t x z j : ℝ}

def view (M : ℝ[X]) (j t : ℝ) := M.eval t / (j - t)

def bill (M : ℝ[X]) (j t : ℝ) :=
  M.eval j / (j - t) ^ 2 - slope (takeRoot M j) t

theorem view_eq (M : ℝ[X]) (ht : t < j) :
    view M j t = M.eval j / (j - t) - (takeRoot M j).eval t := by
  rw [view,read M j t]
  have h := sub_pos.mpr ht
  field_simp
  ring

theorem deriv_view (h : M.natDegree ≤ 4) (ht : t < j) :
    HasDerivAt (view M j) (bill M j t) t := by
  have hd : (takeRoot M j).natDegree ≤ 4 := (size (n := 3) h j).trans (by decide)
  have hd' := (hasDerivAt_const t (M.eval j)).div
    ((hasDerivAt_id' t).const_sub j) (sub_pos.mpr ht).ne'
  have hp := hd'.sub (slope_at hd t)
  simp only [zero_mul,mul_neg,mul_one,sub_neg_eq_add,zero_add] at hp
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds ht] with u hu
  exact view_eq M hu

theorem cubic (h : M.natDegree ≤ 3) (z x : ℝ) :
    (x - z) * (slope M x + slope M z) - 2 * (M.eval x - M.eval z) =
      (x - z) ^ 3 * M.coeff 3 := by
  have he : M.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hd := h.trans (show 3 ≤ 4 by decide)
  rw [expand hd,expand hd]
  unfold CutPrice.slope
  rw [he]
  ring

theorem pole (A : ℝ) (hz : z < j) (hx : x < j) :
    (x - z) * (A / (j - x) ^ 2 + A / (j - z) ^ 2) -
      2 * (A / (j - x) - A / (j - z)) =
      (x - z) ^ 3 * (A / (j - x) ^ 2 / (j - z) ^ 2) := by
  have hz' := sub_pos.mpr hz
  have hx' := sub_pos.mpr hx
  field_simp
  ring

/-- The identity is exact, including a possible vanishing residue. -/
theorem hermite (h : M.natDegree ≤ 4) (hz : z < j) (hx : x < j) :
    (x - z) * (bill M j x + bill M j z) - 2 * (view M j x - view M j z) =
      (x - z) ^ 3 * (M.eval j / (j - x) ^ 2 / (j - z) ^ 2 - M.coeff 4) := by
  have he := cubic (size (n := 3) h j) z x
  rw [height h] at he
  rw [view_eq M hx,view_eq M hz]
  unfold bill
  linear_combination pole (M.eval j) hz hx - he

end
end SPR.N9.CrossedPrice
