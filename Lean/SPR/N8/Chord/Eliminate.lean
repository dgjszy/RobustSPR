import SPR.N8.Chord.Scaling

/-!
# Eliminate the unknown contact sum in the remaining branch

The coefficient left by subtracting the price is negative. The second
test gives precisely the upper bound on M needed in this case.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

def gap := P.prod*P.lastSlope-P.firstSlope-2*(P.Y+P.ell)*(1/P.ratio-1)

def joint :=
  (1 - P.Y * P.factor) * P.ratio * P.gap - (1 - P.ratio + P.delta) * (1 - P.Y) * (1 - P.ell)
    -(1 - P.ratio * P.Y) * P.factor * P.mid

theorem core_gap : P.core =
    P.ratio * P.gap + (1 - P.ratio) * (P.mid - P.M) := by
  unfold core gap mid M
  rw [← P.mass_eq]
  have h : P.ratio*(1/P.ratio) = 1 := mul_div_cancel₀ _ P.sp.ne'
  linear_combination 2*(P.Y+P.ell)*h

theorem factor_one : P.Y * P.factor < 1 := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr P.YT).le
  rw [one_mul,mul_comm P.Y,P.factor_eq]
  exact sub_lt_sub_right (P.L1.trans (P.oneA.trans P.AT)) _

theorem joint_neg (F : P.Sheets) (hs : P.switched = true) : P.joint < 0 := by
  have hb : 0 < 1-P.ratio+P.delta := by linarith only [P.not_high hs]
  have h₁ := P.core_lt F hs
  rw [P.core_gap] at h₁
  have h₂ := mul_lt_mul_of_pos_left h₁ (sub_pos.mpr P.factor_one)
  have h₃ := mul_lt_mul_of_pos_left (P.M_upper F hs) hb
  unfold joint delta
  unfold delta at h₂ h₃
  linarith only [h₂,h₃]

theorem lT : P.invA * P.T = P.p := by
  unfold Layout.invA Layout.p
  ring

/-- The left side before substitution of the first-order jets. -/
def unscaled :=
  (P.p - P.invA * P.L) * (P.invA * P.gap)
    -(1 - P.Y) * (P.dual - P.invA) * (1 - P.ell) * (P.p - P.invA * P.Y)
    -(P.L - P.Y) / P.Y * ((P.dual - P.invA * P.Y) * (P.invA * P.mid)
      +P.invA * P.dual * (1 - P.Y) ^ 2 * (1 - P.ell))

theorem unscaled_eq :
    P.unscaled = P.invA * (P.T - P.Y) * P.dual * P.joint := by
  have he : (P.L-P.Y)/P.Y = P.factor*(P.T-P.Y) :=
    (div_mul_cancel₀ _ (sub_pos.mpr P.YT).ne').symm
  rw [unscaled,he,joint,delta,← P.lT]
  linear_combination (P.invA*(P.T-P.Y))*(
    -(1-P.Y*P.factor)*P.gap-(1-P.Y)*(1-P.ell)-P.Y*P.factor*P.mid)*P.dual_eq +
      P.invA^2*P.gap*P.factor_eq

theorem unscaled_neg (F : P.Sheets) (hs : P.switched = true) : P.unscaled < 0 := by
  rw [P.unscaled_eq]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos P.lp (sub_pos.mpr P.YT)) P.dualp)
    (P.joint_neg F hs)

end
end SPR.N8.Back.Expanded
