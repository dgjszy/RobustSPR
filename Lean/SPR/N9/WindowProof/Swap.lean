import SPR.N9.PeakReserve.Square

/-!
# Reversing a positive square charge

The normalized square penalty increases with the length of the
interval. Its two arguments can then be interchanged if the demand
is strictly positive. At zero demand this interchange is invalid.
-/

noncomputable section
namespace SPR.N9.WindowProof
open PeakReserve

variable {a b c x y z : ℝ}

theorem square_back (ha : 0 ≤ a) (h : Real.sqrt a + Real.sqrt b ≤ Real.sqrt c) :
    a ≤ cost c b := by
  rw [cost]
  have he : Real.sqrt a ≤ max 0 (Real.sqrt c - Real.sqrt b) :=
    le_trans (by linarith only [h] : Real.sqrt a ≤ Real.sqrt c - Real.sqrt b)
      (le_max_right _ _)
  exact (Real.sq_sqrt ha).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) he _)

theorem swap (ha : 0 < a) (hb : 0 ≤ b) (h : a ≤ cost c b) : b ≤ cost c a := by
  have he := Real.sqrt_le_sqrt h
  rw [cost,Real.sqrt_sq (le_max_left _ _)] at he
  have hp := Real.sqrt_pos.mpr ha
  have hm := (le_max_iff.mp he).resolve_left (not_le.mpr hp)
  exact square_back hb (by linarith only [hm])

theorem larger (hx : 0 < x) (hy : x ≤ y) (z : ℝ) :
    cost (x^2) z / x ≤ cost (y^2) z / y := by
  have hp := hx.trans_le hy
  rw [cost,cost,Real.sqrt_sq hx.le,Real.sqrt_sq hp.le,div_le_div_iff₀ hx hp]
  by_cases hh : x ≤ Real.sqrt z
  · rw [max_eq_left (sub_nonpos.mpr hh),zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact mul_nonneg (sq_nonneg _) hx.le
  have ha := sub_pos.mpr (not_le.mp hh)
  have hb := sub_pos.mpr ((not_le.mp hh).trans_le hy)
  rw [max_eq_right ha.le,max_eq_right hb.le]
  have he : (x - Real.sqrt z) * y ≤ (y - Real.sqrt z) * x := by
    linarith only [mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg z)]
  have hd := mul_le_mul (sub_le_sub_right hy (Real.sqrt z)) he
    (mul_pos ha hp).le hb.le
  linarith only [hd]

theorem reverse_bound (hx : 0 < x) (hy : x ≤ y) (ha : 0 < a) (hz : 0 ≤ z)
    (h : a * x ≤ cost (x^2) z) : z ≤ cost (y^2) (a * y) :=
  swap (mul_pos ha (hx.trans_le hy)) hz ((le_div_iff₀ (hx.trans_le hy)).mp
    (((le_div_iff₀ hx).mpr h).trans (larger hx hy z)))

theorem pair_back (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : a * (Real.sqrt x + Real.sqrt y)^2 ≤ z) : a * y ≤ cost z (a * x) := by
  apply square_back (mul_nonneg ha hy)
  rw [Real.sqrt_mul ha,Real.sqrt_mul ha,← mul_add,add_comm (Real.sqrt y)]
  have he := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul ha,Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    at he

end SPR.N9.WindowProof
end
