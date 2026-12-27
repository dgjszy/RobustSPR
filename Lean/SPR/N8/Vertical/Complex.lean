import SPR.N8.Vertical.Mapped

/-!
# Recovering three polynomial identities before complex evaluation
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

def linear (r : ℝ) := C r - X

def quadC (A : Pair) := linear A.m ^ 2 + C (A.p-A.m^2)

theorem eval_linear (r x : ℝ) : (linear r).eval x = r - x := by simp [linear]

theorem eval_pair (A : Pair) (x : ℝ) : (quadC A).eval x = A.val x := by
  simp only [quadC,eval_add,eval_pow,eval_linear,eval_C,Pair.val,Twin.quad]
  ring

theorem poly₀ : S = C (S.coeff 8) *
    (linear P.a * linear P.b * linear P.w * linear P.y) ^ 2 := by
  apply Polynomial.funext
  intro x
  simp only [P.first,eval_mul,eval_pow,eval_linear,eval_C,line]

theorem poly₁ : Q = C (Q.coeff 8) *
    (linear P.u ^ 2 * linear P.v ^ 2 * quadC P.L * quadC P.M) := by
  apply Polynomial.funext
  intro x
  simp only [P.ordered_factor,eval_mul,eval_pow,eval_linear,eval_pair,eval_C]

theorem poly_gap :
    S = Q + C P.p * (linear P.r * linear P.c * linear P.d * linear P.j) * P.E := by
  apply Polynomial.funext
  intro x
  simp only [P.gap,eval_add,eval_mul,eval_linear,eval_C,four]

theorem linear_norm (r : ℝ) (t : ℂ) : ‖aeval t (linear r)‖ = ‖(r : ℂ) - t‖ := by
  rw [linear,map_sub,aeval_C,aeval_X]
  rfl

theorem c_norm {r : ℝ} (hr : 0 ≤ r) (t : ℂ) : ‖aeval t (C r)‖ = r := by
  rw [aeval_C]
  exact (Complex.norm_real r).trans (Real.norm_of_nonneg hr)

theorem pair_norm {A : Pair} (ha : 0 ≤ A.m) (t : ℂ) :
    ‖aeval t (quadC A)‖ ≤ ‖(A.m : ℂ) - t‖^2 + (A.p - A.m ^ 2) := by
  rw [quadC,map_add]
  refine (norm_add_le _ _).trans ?_
  rw [map_pow,norm_pow,linear_norm,c_norm (sub_nonneg.mpr (A.bound ha))]

theorem width_norm {t : ℂ} (ht : ‖t‖ ≤ P.d) : ‖aeval t P.E‖ ≤ P.E.eval P.d := by
  refine le_trans ?_ (P.ew.mono (norm_nonneg t) ht)
  rw [aeval_eq_sum_range,eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul,Real.norm_of_nonneg (P.ew.coeff i),norm_pow]

end Sheets

end
end SPR.N8.Vertical
