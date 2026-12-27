import SPR.N8.Chord.Eliminate

/-!
# Limiting the cost of the second upper reading

The same two width coefficients occur in both jets. Their extra
coefficient after elimination is controlled by the dual scale and
the location of the actual third upper root.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

theorem dual_cap : P.dual * P.massRoot = P.q := by
  rw [← P.mass_eq,← mul_assoc,P.dual_eq,P.prod_eq,mul_left_comm P.invA,
    ← mul_assoc,P.Ai_eq,one_mul]

theorem dual_HL : P.dual * P.H * P.L = P.p * P.X * P.W := by
  have h : P.massRoot*(P.p*P.X) = P.R*P.W := by
    have hx := P.Xp
    have hy := P.Yp
    have hp := P.pp
    rw [massRoot,ell,D]
    field_simp
  apply mul_right_cancel₀ P.massp.ne'
  rw [mul_right_comm (P.dual*P.H),mul_right_comm P.dual,P.dual_cap]
  have h₂ : P.W^2*P.R = P.q*P.H*P.L := by
    rw [P.W_sq,div_mul_cancel₀ _ P.Rp.ne']
  linear_combination -P.W*h-h₂

theorem dual_lt (hs : P.switched = true) : P.dual * P.L < P.p * P.Y := by
  apply lt_of_mul_lt_mul_right _ P.Hp.le
  rw [mul_right_comm,P.dual_HL,mul_right_comm P.p P.Y]
  exact mul_lt_mul_of_pos (mul_lt_mul_of_pos_left P.XH P.pp) (P.WY hs)
    (mul_pos P.pp P.Xp) P.Yp

theorem denom : 0 < P.p - P.invA * P.L :=
  sub_pos.mpr ((mul_lt_of_lt_one_right P.lp P.L1).trans P.p_inv)

def penalty := P.invA*(P.dual-P.invA*P.Y)*(P.L-P.Y)/P.Y/(P.p-P.invA*P.L)

theorem penalty_lt (hs : P.switched = true) : P.penalty < P.invA * (1 - P.G) := by
  have hc : (P.dual-P.invA*P.Y)*P.L < P.Y*(P.p-P.invA*P.L) := by
    linarith only [P.dual_lt hs]
  have hg : P.L-P.Y < (1-P.G)*P.L := by
    linarith only [(mul_lt_of_lt_one_right P.Gp P.L1).trans (P.GY hs)]
  have ha := mul_lt_mul_of_pos_right hc (sub_pos.mpr P.YL)
  have hb := mul_lt_mul_of_pos_left hg (mul_pos P.Yp P.denom)
  rw [penalty,div_lt_iff₀ P.denom,div_lt_iff₀ P.Yp]
  apply lt_of_mul_lt_mul_left _ P.Lp.le
  linarith only [mul_lt_mul_of_pos_left (ha.trans hb) P.lp]

theorem first_coeff (hs : P.switched = true) :
    P.θ ^ 2 - P.invA + P.penalty ≤ 1 / P.G - P.invA := by
  have hg : 1-P.invA*P.G ≤ 1/P.G-P.invA := by
    rw [le_sub_iff_add_le,le_div_iff₀ P.Gp]
    have hh := mul_le_mul_of_nonneg_right (mul_lt_of_lt_one_right P.lp P.G1).le
      (sub_nonneg.mpr P.G1.le)
    linarith only [hh,mul_le_mul_of_nonneg_right P.l1.le (sub_nonneg.mpr P.G1.le)]
  linarith only [hg,P.penalty_lt hs,P.θq_le,P.q1]

theorem last_coeff (hs : P.switched = true) :
    2 * P.θ ^ 2 - P.invA + P.penalty ≤ (1 / P.G - P.invA) / (1 - P.G) := by
  have hg : 2-P.invA*P.G ≤ (1/P.G-P.invA)/(1-P.G) := by
    rw [le_div_iff₀ (sub_pos.mpr P.G1),le_sub_iff_add_le,le_div_iff₀ P.Gp]
    have he := sub_pos.mpr P.G1
    have h₁ := mul_pos (mul_pos (sub_pos.mpr P.l1) P.Gp) (add_pos he (sq_pos_of_pos P.Gp))
    linarith only [h₁,pow_pos he 3]
  linarith only [hg,P.penalty_lt hs,P.θq_le,P.q1]

end
end SPR.N8.Back.Expanded
