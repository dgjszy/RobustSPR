import SPR.N8.Vertical.Budget
import SPR.N8.Vertical.Right

/-!
# The half-frequency test survives a vanishing outer width

Using the budget before dividing by w² keeps a positive lower bound
on f even when the cell has a zero lower endpoint for w.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal.Scale (cut_pos)

namespace Full

variable (F : Full)

def smallPrice :=
  F.η * F.τ * (3 + 3 * (F.s / F.k) + (F.s / F.k) ^ 2 + F.w ^ 2 * F.bound / F.k ^ 2) / (1 - F.a)

theorem cost : F.r < F.w ^ 2 * F.smallPrice := by
  have h := F.left_bound ((mul_le_mul_of_nonneg_left F.far F.sp.le).trans F.nh.le)
    F.nh.le (l := 0) le_rfl zero_lt_one
  simp only [mul_zero,one_mul,sub_zero,add_zero,mul_one,one_pow] at h
  have hk := F.kp
  have ha := sub_pos.mpr F.at'
  have he : (1-F.a)*(F.k+F.r) < F.k*(1+F.x)^3 := by
    apply lt_of_mul_lt_mul_left _ hk.le
    have hx := mul_pos (mul_pos F.PP F.xp) (mul_pos ha (mul_pos hk (add_pos hk F.rp)))
    linarith only [h,hx]
  have hg : F.a*F.k ≤ F.s * (F.w^2*F.bound/F.k^2) := by
    rw [F.level]
    convert F.small using 1
    ring
  unfold smallPrice
  rw [← mul_div_assoc,lt_div_iff₀ ha,← mul_assoc,show F.w^2*(F.η*F.τ)=F.s by rw [F.level];ring]
  generalize F.bound = H at *
  unfold Scale.x at he
  field_simp at he hg ⊢
  linarith only [he,hg]

theorem paid : 1 < F.smallPrice :=
  lt_of_mul_lt_mul_left (by rw [mul_one]; exact F.wr.trans F.cost)
    (sq_nonneg F.w)

theorem reciprocal : 1 / F.smallPrice < F.f := by
  rw [div_lt_iff₀ (zero_lt_one.trans F.paid)]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg F.w)
  rw [mul_one]
  linarith only [F.rw',mul_lt_mul_of_pos_right F.cost F.fp]

theorem half :
    1 / 2 * max 0 (1 - F.w ^ 2 * F.smallPrice) * F.minimum (1 / 2) <
      (1 - 1 / F.smallPrice * (1 / 2)) ^ 2 := by
  have hv := (show (1:ℝ)/2 < 1 by norm_num)
  have h₁ := F.lower (by norm_num) hv
  have h₂ := cut_pos F.sp F.st hv.le
  have hk := F.kp
  have ha := F.ap
  have hm : 0 ≤ F.minimum (1/2) := by unfold minimum; positivity
  have hl := max_le (sub_nonneg.mpr F.rt.le) (sub_le_sub_left F.cost.le 1)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h₁
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by norm_num)) hm)
  have ht : F.rebate₀ (1/2) ≤ 1 := sub_le_self _
    (mul_nonneg F.tp.le (mul_nonneg F.sp.le (by norm_num)))
  refine (h₁.trans_le (mul_le_of_le_one_right (by positivity) ht)).trans_le
    ((mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (cut_pos F.hp F.ht hv.le).le
      (sub_le_self _ (by have := F.hp; positivity)))).trans ?_)
  exact pow_le_pow_left₀ (cut_pos F.fp F.ft hv.le).le
    (sub_le_sub_left (mul_le_mul_of_nonneg_right F.reciprocal.le (by norm_num)) _) 2

end Full

end
end SPR.N8.Vertical

