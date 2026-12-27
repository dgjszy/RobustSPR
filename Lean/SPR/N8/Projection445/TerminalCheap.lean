import SPR.N8.Projection445.Terminal

/-!
# A second terminal estimate using order alone
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44

namespace Profile

variable (P : Profile)

theorem K₀ : P.κ < P.realK :=
  one_div_lt_one_div_of_lt (add_pos zero_lt_one P.G.Kp) (add_lt_add_right P.G.Kx _)

/-- This bound only needs the last true lower odd root beyond y. -/
theorem terminal_ratio (h : P.G.N < P.G.y) :
    P.Z₁ ≤ P.dist * (P.M - P.G.t) / (P.M - P.κ) * ((P.M - P.n) / (P.M - P.G.J)) := by
  have hn : P.G.J < P.realN :=
    one_div_lt_one_div_of_lt (add_pos zero_lt_one P.G.Np) (add_lt_add_right h _)
  have hn' : P.realN ≤ P.M :=
    one_div_le_one_div_of_le (add_pos zero_lt_one P.G.lp) (add_le_add_right P.G.lN _)
  have hk := sub_pos.mpr P.κM
  have hj := sub_pos.mpr P.JM
  have hp := mul_pos (sub_pos.mpr P.tM) (sub_pos.mpr P.nM)
  have hq := mul_le_mul (sub_le_sub_left P.K₀.le P.M)
    (sub_le_sub_left hn.le P.M) (sub_nonneg.mpr hn') hk.le
  rw [Z₁, tail, mul_assoc _ (P.M - P.realK)]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq hp.le) P.dist_pos.le) P.sep_pos.le) ?_
  field_simp
  exact le_rfl

theorem residual_pos : 0 ≤ P.residual := by
  unfold residual
  linarith only [sq_nonneg (P.M - P.U), P.variance]

theorem split {x : ℝ} (hx : 0 ≤ x) (hu : P.U ≤ x * P.n) (h1 : x ≤ 1) :
    (P.M * (1 - x)) ^ 2 ≤ P.lam₀ * P.late * (P.M + P.G.U) := by
  apply le_trans _ P.terminal
  have he : P.M * (1 - x) ≤ P.M - P.U := by
    linarith only [hu, mul_le_mul_of_nonneg_left P.nM.le hx]
  have ha := pow_le_pow_left₀ (mul_nonneg P.Mp.le (sub_nonneg.mpr h1)) he 2
  apply le_trans ha
  unfold residual
  linarith only [P.variance]

end Profile

end
end SPR.N8.Projection445
