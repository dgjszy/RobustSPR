import SPR.N8.Vertical.Complex

/-!
# Norm identities at a common complex argument
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

theorem norm₀ (t : ℂ) : ‖aeval t S‖ = S.coeff 8 *
    (‖aeval t (linear P.a)‖^2*‖aeval t (linear P.b)‖^2*
    ‖aeval t (linear P.w)‖^2*‖aeval t (linear P.y)‖^2) := by
  conv_lhs => rw [P.poly₀]
  simp only [map_mul,map_pow,norm_mul,norm_pow,c_norm P.positive.le,mul_pow]

theorem norm₁ (t : ℂ) : ‖aeval t Q‖ = Q.coeff 8 *
    (‖aeval t (linear P.u)‖^2*‖aeval t (linear P.v)‖^2*
    ‖aeval t (quadC P.L)‖*‖aeval t (quadC P.M)‖) := by
  conv_lhs => rw [P.poly₁]
  simp only [map_mul,map_pow,norm_mul,norm_pow,c_norm P.pos.le]

theorem norm_gap (t : ℂ) :
    ‖aeval t S‖ ≤ ‖aeval t Q‖ + P.p * (‖aeval t (linear P.r)‖*‖aeval t (linear P.c)‖*
      ‖aeval t (linear P.d)‖*‖aeval t (linear P.j)‖)*‖aeval t P.E‖ := by
  conv_lhs => rw [P.poly_gap,map_add]
  refine (norm_add_le _ _).trans ?_
  simp only [map_mul,norm_mul,c_norm P.pp.le,le_refl]

end Sheets

end
end SPR.N8.Vertical
