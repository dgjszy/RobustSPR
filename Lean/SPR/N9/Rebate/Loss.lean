import Mathlib.Tactic

/-!
# Reversed amplitude as a function of a lower bound on lost distance
-/
namespace SPR.N9.Rebate
noncomputable section

/-- Upper envelope, in terms of upper bounds on the first true root. -/
def cap (M t : ℝ) := (1 + t / (1 + M * t)) / (1 + t)

theorem cap_form {M t : ℝ} (hm : 0 ≤ M) (ht : 0 ≤ t) :
    cap M t = 1 - M * t ^ 2 / ((1 + M * t) * (1 + t)) := by
  unfold cap
  field_simp
  ring

theorem cap_le {M a b : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ a) (hab : a ≤ b) :
    cap M b ≤ cap M a := by
  have hb := ha.trans hab
  rw [cap_form hm hb,cap_form hm ha]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply sub_nonneg.mp
  convert mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hab))
    (show 0 ≤ a + b + a*b*(1+M) by positivity) using 1
  ring

theorem cap_div {M a b : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b < 1) :
    cap M a / (1 - a) ≤ cap M b / (1 - b) := by
  have hp := ha.trans hab
  have h₁ := sub_pos.mpr hb
  have h₂ := sub_pos.mpr (hab.trans_lt hb)
  rw [cap,cap,div_div,div_div]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · apply add_le_add_right
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hab]
  nlinarith only [sq_le_sq' (by linarith only [ha,hp] : -b ≤ a) hab]

/-- Retain the true coefficient ρ/η when the bound is below η. -/
theorem insured {M r y t : ℝ} (hm : 0 ≤ M) (hr : 0 < r) (hy : r < y)
    (hu : y < 1) (ht : 0 ≤ t) (h : r ≤ 1 - t) :
    r / y * cap M (1 - y) ≤ cap M t := by
  have yp := hr.trans hy
  have hd := sub_pos.mpr hu
  rcases le_total t (1 - y) with h₁|h₁
  · refine le_trans ?_ (cap_le hm ht h₁)
    have hp : 0 < cap M (1 - y) := by unfold cap; positivity
    exact mul_le_of_le_one_left hp.le ((div_lt_one yp).mpr hy).le
  have hu' : t < 1 := by linarith only [hr,h]
  have k := cap_div hm hd.le h₁ hu'
  rw [sub_sub_cancel,div_le_div_iff₀ yp (sub_pos.mpr hu')] at k
  rw [div_mul_eq_mul_div,div_le_iff₀ yp]
  have hp : 0 < cap M (1 - y) := by unfold cap; positivity
  exact (mul_le_mul_of_nonneg_right h hp.le).trans (by linarith only [k])

end
end SPR.N9.Rebate
