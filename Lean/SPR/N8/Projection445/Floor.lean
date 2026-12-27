import SPR.N8.Projection445.TerminalCheap

/-!
# A lower mass estimate using the two true odd poles
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44

namespace Profile

variable (P : Profile)

theorem kx : P.G.k = (1+P.G.x)*P.G.t := rfl

theorem real_floor (h : P.G.N < P.G.y) :
    (1+P.G.K)*P.G.t*((1+P.G.N)*P.G.J) ≤ P.G.k := by
  have hu : (1+P.G.N)*P.G.J ≤ 1 := by
    rw [Geometry.J,mul_one_div,div_le_one (add_pos zero_lt_one P.G.yp)]
    exact add_le_add_right h.le _
  exact (mul_le_of_le_one_right
    (mul_pos (add_pos zero_lt_one P.G.Kp) P.G.tpos).le hu).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right P.G.Kx.le _) P.G.tpos.le)

/-- This estimate keeps the square of the effective scale. -/
theorem lowerV (h : P.G.N < P.G.y) :
    P.lam₀ * P.scale^2 * P.G.i * P.G.U * P.G.k * P.n ≤
    P.V * P.G.s * P.G.J := by
  apply le_of_mul_le_mul_right _ P.G.kp
  have hh := congrArg (fun x => x * P.G.s) P.mass
  dsimp only at hh
  rw [mul_assoc _ _ P.n, mul_right_comm (_/_ * _ * _ * _) _ P.G.s] at hh
  have hs := P.G.sp
  have hv := P.Vp
  have hj := P.G.Jpos
  calc
    _ = (P.lam₀ / P.G.s * P.scale ^ 2 * P.G.i * P.G.U * P.G.s) * (P.G.k ^ 2 * P.n) := by
      field_simp
    _ = P.V * P.G.s * P.G.J * ((1+P.G.K)*P.G.t*((1+P.G.N)*P.G.J)) := by
      rw [← hh]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (P.real_floor h) (by positivity)

end Profile

end
end SPR.N8.Projection445
