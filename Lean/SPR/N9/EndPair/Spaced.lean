import SPR.N9.EndPair.Compare

/-!
# Cancel the common knot separation before using the area comparison
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open HighBill

theorem relative_cut :
    C.q*(C.p-C.γ)*(C.δ-C.N)*(C.W-C.q) ≤
      (C.N-C.p)*(C.q-C.δ)*(C.γ*(C.W-C.q)+C.p*(C.q-C.γ)) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr C.pq)
  linarith only [C.relative]

theorem distance :
    (C.p-C.γ)*(C.δ-C.N)*(C.q-C.N) ≤ (C.N-C.p)*(C.q-C.δ)*C.p := by
  have hp := sub_pos.mpr C.pN
  have hw := sub_pos.mpr C.qW
  have ha := sub_pos.mpr (C.Nδ.trans C.δq)
  have hh : C.γ*(C.q-C.N) + C.p*(C.N-C.γ) ≤ C.p*C.q := by
    linarith only [mul_pos (sub_pos.mpr C.γp) ha,
      mul_pos C.pp (C.origin.trans (C.αi.trans (C.iY.trans C.Yγ)))]
  have h : (C.γ*(C.W-C.q)+C.p*(C.q-C.γ))*(C.q-C.N) ≤ C.p*C.q*(C.W-C.q) := by
    linarith only [mul_le_mul_of_nonneg_left C.spacing C.pp.le,
      mul_le_mul_of_nonneg_right hh hw.le]
  apply le_of_mul_le_mul_left _ (mul_pos C.posq hw)
  linarith only [mul_le_mul_of_nonneg_right C.relative_cut ha.le,
    mul_le_mul_of_nonneg_left h (mul_pos hp (sub_pos.mpr C.δq)).le]

/-- Exactly the spacing needed by both scalar endpoint estimates. -/
theorem spaced : Table.spaced C.P := by
  change (C.q-C.N)*((C.p-C.γ)*(C.δ-C.p)) ≤
    (C.N-C.p)*(C.γ*(C.q-C.δ)+(C.p-C.γ)*(C.q-C.p)+(C.p-C.γ)*(C.q-C.p)-
      (C.p-C.γ)*(C.δ-C.p))
  linarith only [C.distance,mul_nonneg (sub_pos.mpr C.γp).le (sq_nonneg (C.N-C.p))]

end Chart

end
end SPR.N9.EndPair
