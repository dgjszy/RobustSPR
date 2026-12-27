import SPR.N9.Terminal.Pinned

/-!
# Actual leading coefficients in the jet ring
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

abbrev S (t : ℝ) := C.B.shift t

def evenCore := C.S C.ρ*C.S C.π*C.S C.γ
def oddCore := C.B.X*C.S C.ξ*C.S C.K

theorem jetX :
    jet C.B C.Xw = const C.hi*(C.S C.r*C.S C.s*C.S C.h*C.S C.l) := by
  have he : C.Xw = Polynomial.C C.hi*((X-Polynomial.C C.r)*(X-Polynomial.C C.s)*
      (X-Polynomial.C C.h)*(X-Polynomial.C C.l)) := by
    apply Polynomial.funext
    intro t
    simp only [C.high,eval_mul,eval_sub,eval_C,eval_X]
  rw [he]
  simp only [map_mul,map_sub,jet_C,jet_X,← const_sub]
  rfl

theorem jetV :
    jet C.B C.Vw = const C.lo*(C.S C.c*C.S C.d*C.S C.j) := by
  have he : C.Vw = Polynomial.C C.lo*((X-Polynomial.C C.c)*(X-Polynomial.C C.d)*
      (X-Polynomial.C C.j)) := by
    apply Polynomial.funext
    intro t
    simp only [C.low,eval_mul,eval_sub,eval_C,eval_X]
  rw [he]
  simp only [map_mul,map_sub,jet_C,jet_X,← const_sub]
  rfl

theorem jetF :
    jet C.B (C.F true) = const (C.lead true true) * (C.evenCore*C.S C.δ) := by
  have he : C.F true = Polynomial.C (C.lead true true)*
      ((X-Polynomial.C C.ρ)*(X-Polynomial.C C.π)*(X-Polynomial.C C.γ)*(X-Polynomial.C C.δ)) := by
    apply Polynomial.funext
    intro t
    simp only [C.Fplus,eval_mul,eval_sub,eval_C,eval_X]
  rw [he]
  simp only [map_mul,map_sub,jet_C,jet_X,← const_sub]
  rfl

theorem jetH :
    jet C.B (C.H false) = const (C.lead false false) * (C.oddCore*C.S C.N) := by
  have he : C.H false = Polynomial.C (C.lead false false)*
      (X*(X-Polynomial.C C.ξ)*(X-Polynomial.C C.K)*(X-Polynomial.C C.N)) := by
    apply Polynomial.funext
    intro t
    simp only [C.Hplus,eval_mul,eval_sub,eval_C,eval_X]
  rw [he]
  simp only [map_mul,map_sub,jet_C,jet_X,← const_sub]
  rfl

end Chart

end
end SPR.N9.Terminal
