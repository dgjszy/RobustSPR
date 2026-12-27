import SPR.N9.EndPair.Distance

/-!
# Weak and true factors in common span units
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair PairWidth

def evenCore := C.S C.ρ*C.S C.π*C.S C.γ
def oddCore := C.S C.ξ*C.S C.K

theorem jetX :
    jet C.span C.Xw = const C.hi*(C.S C.r*C.S C.s*C.S C.h*C.S C.l) := by
  rw [Xw,C.weak_fact]
  simp only [nodeProduct,Fin.prod_univ_four,map_mul,map_sub,jet_C,jet_X,mul_assoc]
  rfl

theorem jetV :
    jet C.span C.Vw = C.span.X*(const C.lo*(C.S C.c*C.S C.d*C.S C.j*C.S C.z)) := by
  rw [Vw,map_mul,jet_X,C.weak_fact]
  simp only [nodeProduct,Fin.prod_univ_four,map_mul,map_sub,jet_C,jet_X,mul_assoc]
  rfl

theorem jetF :
    jet C.span (C.F true) = const C.κ*(C.evenCore*C.S C.δ) := by
  rw [F,C.four false true (Or.inl rfl)]
  simp only [map_mul,map_sub,jet_C,jet_X]
  rfl

theorem jetH :
    jet C.span (C.H true) = const C.θ*(C.oddCore*C.S C.N*C.S C.W) := by
  rw [H,C.four true true (Or.inr rfl)]
  simp only [map_mul,map_sub,jet_C,jet_X]
  rfl

theorem hip : 0 < C.hi := C.lead false
theorem lop : 0 < C.lo := C.lead true

end Chart

end
end SPR.N9.EndPair
