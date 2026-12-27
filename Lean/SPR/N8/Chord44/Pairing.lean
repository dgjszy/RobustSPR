import SPR.N8.Chord44.Squares

/-!
# Pair each loss with an earlier gain

The mixed term in X and Y converts the remaining gain into a term
with factor D - λ. No order between Y and H is needed here.
-/

namespace SPR.N8.Chord44.Expanded

noncomputable section

variable (P : Expanded)

theorem gain_nn {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : 0 ≤ P.gain x := by
  have h₀ := (one_le_div hx).mpr (h.trans P.R1)
  exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (P.l1.trans h₀))

private theorem compare {x z : ℝ} (hx : 0 < x) (hxz : x < z) (hz : z < 1) :
    (1 - P.θ) * P.loss z ≤ (1 - P.θ ^ 2) * P.gain x := by
  have ht := sub_nonneg.mpr P.θ1
  have h₁ := (one_le_div hx).mpr ((hxz.trans hz).le.trans P.R1)
  have h₂ : P.R*P.θ/z ≤ P.R/x := by
    exact div_le_div₀ P.Rp.le (mul_le_of_le_one_right P.Rp.le P.θ1) hx hxz.le
  have h₃ : P.loss z ≤ P.gain x := by
    unfold loss gain
    rw [mul_comm (1-z),mul_comm (1-x)]
    exact mul_le_mul (sub_le_sub_right h₂ _) (sub_le_sub_left hxz.le _)
      (sub_nonneg.mpr hz.le) (sub_nonneg.mpr (P.l1.trans h₁))
  refine (mul_le_mul_of_nonneg_left h₃ ht).trans ?_
  have he : P.θ^2 ≤ P.θ := by
    rw [pow_two]
    exact mul_le_of_le_one_right P.θp.le P.θ1
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left he _) (P.gain_nn hx (hxz.trans hz).le)

/-- Reserve one copy of the mixed term to pay for the width. -/
theorem residual_ge : (1 - P.X) * (1 - P.Y) * (P.D - 1) ≤ P.residual := by
  have hl := P.compare P.Xp P.XH (P.HL.trans P.L1)
  have hr := P.compare P.Yp P.YL P.L1
  have h := sub_nonneg.mpr (P.θq_le.trans P.q1)
  have hx := mul_nonneg h (P.gain_nn P.Xp P.X1.le)
  have hy := mul_nonneg h (P.gain_nn P.Yp P.Y1.le)
  have ht := mul_nonneg (sub_nonneg.mpr P.X1.le) (sub_nonneg.mpr P.Y1.le)
  have he : P.invA * P.θ^2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) P.l1).trans (P.θq_le.trans P.q1)
  unfold residual
  linarith only [P.spread,hl,hr,hx,hy,mul_nonneg ht (sub_nonneg.mpr P.D1.le),
    mul_nonneg ht (sub_nonneg.mpr he)]

end
end SPR.N8.Chord44.Expanded
