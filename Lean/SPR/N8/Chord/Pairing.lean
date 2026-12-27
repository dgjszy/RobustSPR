import SPR.N8.Chord.Squares

/-!
# Pair each loss with an earlier gain

The mixed term in X and Y converts the remaining gain into a term
with factor D - λ. No order between Y and H is needed here.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

theorem gain_nn {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : 0 ≤ P.gain x := by
  have h₀ := (one_le_div hx).mpr (h.trans P.R1)
  exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (P.l1.le.trans h₀))

private theorem compare {x z : ℝ} (hx : 0 < x) (hxz : x < z) (hz : z < 1) :
    (1 - P.θ) * P.loss z ≤ (1 - P.θ ^ 2) * P.gain x := by
  have ht := sub_nonneg.mpr P.θ1.le
  have h₁ := (one_le_div hx).mpr ((hxz.trans hz).le.trans P.R1)
  have h₂ : P.R*P.θ/z ≤ P.R/x := by
    exact div_le_div₀ P.Rp.le (mul_lt_of_lt_one_right P.Rp P.θ1).le hx hxz.le
  have h₃ : P.loss z ≤ P.gain x := by
    unfold loss gain
    rw [mul_comm (1-z),mul_comm (1-x)]
    exact mul_le_mul (sub_le_sub_right h₂ _) (sub_le_sub_left hxz.le _)
      (sub_nonneg.mpr hz.le) (sub_nonneg.mpr (P.l1.le.trans h₁))
  refine (mul_le_mul_of_nonneg_left h₃ ht).trans ?_
  have he : P.θ^2 ≤ P.θ := by
    rw [pow_two]
    exact (mul_lt_of_lt_one_right P.θp P.θ1).le
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left he _) (P.gain_nn hx (hxz.trans hz).le)

private theorem mixed :
    (1 - P.θ ^ 2) * ((1 - P.X) * (1 - P.Y) * P.D) ≤
      2 * (1 - P.X) * (1 - P.Y) * (P.D - P.invA * P.θ ^ 2) := by
  have he := mul_le_mul_of_nonneg_right P.l1.le (sq_nonneg P.θ)
  have h : (1-P.θ^2)*P.D ≤ 2*(P.D-P.invA*P.θ^2) := by
    linarith only [P.D1,he,P.θq_le,P.q1,le_mul_of_one_le_right (sq_nonneg P.θ) P.D1.le]
  have h₁ := mul_nonneg (sub_nonneg.mpr P.X1.le) (sub_nonneg.mpr P.Y1.le)
  linarith only [mul_le_mul_of_nonneg_left h h₁]

/-- Lower bound on the second group of the decomposition. -/
theorem residual_ge : (1 - P.θ ^ 2) * (1 - P.X) * (P.D - P.invA) ≤ P.residual := by
  have x : P.R/P.X = P.D*P.Y := by
    rw [div_eq_iff P.Xp.ne',← P.Dxy]
    ring
  have h : (1-P.X)*(P.D-P.invA) = P.gain P.X+(1-P.X)*(1-P.Y)*P.D := by
    rw [gain,x]
    ring
  rw [mul_assoc,h,residual]
  have hl := P.compare P.Xp P.XH (P.HL.trans P.L1)
  have hr := P.compare P.Yp P.YL P.L1
  have hy := mul_nonneg (sub_nonneg.mpr (P.θq_le.trans P.q1.le)) (P.gain_nn P.Yp P.Y1.le)
  linarith only [P.spread,hl,hr,P.mixed,hy]

end
end SPR.N8.Back.Expanded
