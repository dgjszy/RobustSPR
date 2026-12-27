import SPR.N9.Origin115.Rate

/-!
# The early gain test with both actual leading coefficients in the single chart
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8 SPR.N9.Twelve
variable (C : Chart)

theorem single_matches (hs : C.row = 6) (L : Twin.Pair) :
    (C.capture hs L).Matches (C.ok.physical true) C.zero := by
  refine ⟨C.pos.le,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  change C.lead true true * (C.gain true/C.gain false) = C.lead true false
  rw [← mul_div_assoc,div_eq_iff (C.gp false).ne']
  unfold gain cost scale
  have hp := C.lp true true
  have hm := C.lp true false
  have hv := C.hp
  field_simp

theorem single_origins (hs : C.row = 6) :
    ∃ L, (C.capture hs L).Live ∧ (C.capture hs L).FirstPart := by
  obtain ⟨P,h,_⟩ := C.real_live hs
  exact ⟨P,h,h.early_cost (C.single_matches hs P)⟩

end
end SPR.N9.Pole44.Chart
