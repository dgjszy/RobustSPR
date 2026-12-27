import SPR.N9.EndPair.Widths

/-!
# The three even interpolation nodes and the odd cubic data
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open RightEven PairJet

theorem four (e u : Bool) (h : e = false ∨ u = true) :
    C.A.A e u = Polynomial.C ((C.A.A e u).coeff 4) *
      ((X-Polynomial.C (C.A.z e u 0))*(X-Polynomial.C (C.A.z e u 1))*
       (X-Polynomial.C (C.A.z e u 2))*(X-Polynomial.C (C.A.z e u 3))) := by
  simpa only [nodeProduct,Fin.prod_univ_four,mul_assoc] using C.factor e u h

theorem edge_eval (e u : Bool) (h : e = false ∨ u = true) (x : ℝ) :
    (C.A.A e u).eval x = (C.A.A e u).coeff 4 *
      ((x-C.A.z e u 0)*(x-C.A.z e u 1)*(x-C.A.z e u 2)*(x-C.A.z e u 3)) := by
  simpa only [eval_mul,eval_C,eval_sub,eval_X] using congrArg (eval x) (C.four e u h)

theorem readE (k : Fin 4) :
    C.E.eval (C.A.z false false k) = C.P.plus C.ρ C.π (C.A.z false false k) := by
  erw [E,normal,eval_mul,eval_C,Data.W,eval_sub,C.root false false k (Or.inl rfl),
    sub_zero,C.edge_eval false true (Or.inl rfl),← mul_assoc,focus,
    inv_mul_cancel₀ (C.Fp true).ne',one_mul]
  rfl

theorem reads {L : Rates} (he : C.E = C.P.expand L) : C.P.Readings C.ρ C.π L := by
  constructor <;> rw [← he]
  · exact C.readE 0
  · exact C.readE 1
  exact C.readE 2

theorem odd_gap : C.Dₒ = RightPair.gap C.η C.ξ C.B C.K C.L C.N C.W (C.μ/C.θ) := by
  have ho : C.A.W true = C.A.A true true - C.H false := rfl
  have hθ : (C.A.A true true).coeff 4 ≠ 0 := C.θp.ne'
  rw [Dₒ,normal,ho,C.H_fact,C.four true true (Or.inr rfl),mul_sub,← mul_assoc,focus,
    ← map_mul,inv_mul_cancel₀ hθ,map_one,one_mul,← mul_assoc,← map_mul,
    mul_neg,← div_eq_inv_mul,map_neg,neg_mul,sub_neg_eq_add]
  rfl

end Chart

end
end SPR.N9.EndPair
