import SPR.N9.Origin115.Single

/-!
# Restore the initial true root in the free-pin orientations
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

theorem free_matches (L : Twin.Pair) :
    (M.moved L).Matches (M.ok.physical true) M.pivot := by
  have he (u : ℝ) : u-M.zero-M.ω = u-M.pivot := by unfold pivot; ring
  refine ⟨M.pivot_pos.le, he _,he _,he _,he _,he _,he _,he _,he _,?_⟩
  change M.lead true true * (M.odds true/M.odds false) = M.lead true false
  rw [← mul_div_assoc,div_eq_iff (M.odds_pos false).ne',← M.scale_odds,← mul_assoc]
  unfold factor
  rw [mul_div_cancel₀ _ (M.lead_pos _ _).ne']

theorem free_origins : ∃ L, (M.moved L).Live ∧ (M.moved L).FirstPart := by
  obtain ⟨R,h⟩ := M.obtain_tail
  obtain ⟨L,hv,_⟩ := h.compare
  exact ⟨L,hv,hv.early_cost (M.free_matches L)⟩

end
end SPR.N9.FreePin.Layout
