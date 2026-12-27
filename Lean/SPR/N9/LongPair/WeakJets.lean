import SPR.N9.LongPair.Pinned

/-!
# Weak and true quartics with their original leading coefficients
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open SPR.General.RadiusBound
def evenCore := C.S C.ρ*C.S C.π*C.S C.γ
def oddCore := C.S C.ξ*C.S C.K

private theorem split4 {a b c d : ℝ} {P : ℝ[X]}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : P.natDegree ≤ 4)
    (ha : P.eval a = 0) (hb : P.eval b = 0) (hc : P.eval c = 0) (he : P.eval d = 0) :
    P = Polynomial.C (P.coeff 4) * ((X-Polynomial.C a)*(X-Polynomial.C b)*
      (X-Polynomial.C c)*(X-Polynomial.C d)) := by
  have hz : ∀ i : Fin 4, P.eval (![a,b,c,d] i) = 0 := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
  simpa only [nodeProduct,Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ,mul_assoc] using! Shift.factor (quartet hab hbc hcd).injective hd hz

theorem jetX :
    jet C.span C.Xw = const C.hi*(C.S C.r*C.S C.s*C.S C.h*C.S C.l) := by
  have hd := C.degree
  have he := split4 (C.R.w_lt (by decide) (by decide) (by omega))
    (C.R.w_lt (by decide) (by decide) (by omega))
    (C.R.w_lt (by decide) (by decide) (by omega))
    (evenAxis_degree_le C.R.ref.degree)
    (C.R.w_even 0 (by omega)) (C.R.w_even 1 (by omega))
    (C.R.w_even 2 (by omega)) (C.R.w_even 3 (by omega))
  rw [coeff_evenAxis] at he
  simp only [one_mul,show (-1:ℝ)^4 = 1 by norm_num] at he
  change jet C.span (evenAxis C.num) = _
  rw [he]
  simp only [map_mul,map_sub,jet_C,jet_X]
  rfl

theorem jetV :
    jet C.span C.Vw = C.span.X*(const C.lo*(C.S C.c*C.S C.d*C.S C.j*C.S C.z)) := by
  have hd := C.degree
  have he := split4 (C.R.w_lt (by decide) (by decide) (by omega))
    (C.R.w_lt (by decide) (by decide) (by omega))
    (C.R.w_lt (by decide) (by decide) (by omega))
    (oddAxis_degree_le C.R.ref.degree)
    (C.R.w_odd 0 (by omega)) (C.R.w_odd 1 (by omega))
    (C.R.w_odd 2 (by omega)) (C.R.w_odd 3 (by omega))
  rw [coeff_oddAxis] at he
  simp only [one_mul,show (-1:ℝ)^4 = 1 by norm_num] at he
  change jet C.span (X * oddAxis C.num) = _
  rw [he]
  simp only [map_mul,map_sub,jet_C,jet_X]
  rfl

theorem jetF :
    jet C.span (C.F true) = const (C.lead false true) *
      (C.evenCore*C.S C.δ) := by
  rw [F,root_factor C.R.ref.stable,Fin.prod_univ_four]
  simp only [map_mul,map_sub,jet_C,jet_X,mul_assoc]
  unfold evenCore
  simp only [mul_assoc]
  rfl

theorem jetH :
    jet C.span (C.H true) = const (C.lead true true) *
      (C.oddCore*C.S C.N*C.S C.W) := by
  rw [H,root_factor C.R.ref.stable,Fin.prod_univ_four]
  simp only [map_mul,map_sub,jet_C,jet_X,mul_assoc]
  unfold oddCore
  simp only [mul_assoc]
  rfl

end Chart

end
end SPR.N9.LongPair
