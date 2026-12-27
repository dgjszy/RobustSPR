import SPR.N9.EndPair.Restore

/-!
# The exact two-sided factorization with both original leading coefficients
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair RightEven PairJet PairWidth PairBridge

theorem even_jet : C.E₀ = const C.κ * jet C.span C.E := by
  rw [E₀,C.regular,map_mul,jet_C]
  rfl

theorem odd_jet : C.D₀ = const C.θ * jet C.span C.Dₒ := by
  rw [D₀,C.regular,map_mul,jet_C]
  rfl

theorem actual :
    C.full*(-C.S C.W) = C.S C.δ *
      (C.head*C.prefixJet*(C.evenCore*C.S C.δ)*jet C.span C.Dₒ +
       C.head*C.prefixJet*(C.oddCore*C.S C.N*(-C.S C.W))*jet C.span C.E) := by
  rw [C.tension,evenW,C.jetX,topF,C.jetF,topH,C.jetH,C.even_jet,C.odd_jet]
  unfold head amount prefixJet frontF
  rw [const_mul,const_mul,const_mul,const_mul,const_mul]
  ring

theorem identity {L : Rates} {a : ℝ} {T : Jet} (he : C.E = C.P.expand L)
    (h : T*C.others = const a*C.head*C.assigned) :
    C.S C.δ * (Desk.leg C.P C.Dₒ C.K (C.leftPay T) + C.P.packet (C.rightPay T) L) =
      const a * (C.S C.first*C.S C.last) := by
  apply SecPair.remove C.other_ne
  rw [mul_assoc,add_mul,C.restore_left h,C.restore_right he h]
  calc
    _ = const a * (C.full*(-C.S C.W)) := by rw [C.actual]; ring
    _ = _ := by rw [C.by_roots]; ring

end Chart

end
end SPR.N9.EndPair
