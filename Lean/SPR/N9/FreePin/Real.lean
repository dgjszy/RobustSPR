import SPR.N9.FreePin.Readings
import SPR.N9.FreePin.Extract

/-!
# Physical four-point criterion, in both directions
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

theorem real_gain {g : ℝ} (hg : 0 ≤ g) (ha : C.oddTest C.a g)
    (hv : C.evenTest C.v g) (hy : C.oddTest C.y g) : C.allowed g := by
  refine ⟨hg,?_,?_,?_⟩
  · apply (C.odd_iff ?_ ?_).mpr ha
    · rw [sheet,taylor_eval,a,sub_add_cancel]
      exact C.low.zero _ _ (by decide) (by decide)
    rw [Vw,taylor_eval,a,sub_add_cancel]
    exact C.low.sign false
  · apply (C.even_iff ?_ ?_).mpr hv
    · rw [sheet,taylor_eval,v,sub_add_cancel]
      exact C.fourH.zero _ _ (by decide) (by decide)
    rw [Xw,taylor_eval,v,sub_add_cancel]
    exact C.fourH.sign true
  · apply (C.odd_iff ?_ ?_).mpr hy
    · rw [sheet,taylor_eval,y,sub_add_cancel]
      exact C.six.zero _ _ (by decide) (by decide)
    rw [Vw,taylor_eval,y,sub_add_cancel]
    exact C.six.sign false

theorem physical {g b : ℝ} (hg : 0 ≤ g) (ha : C.oddTest C.a g)
    (hv : C.evenTest C.v g) (hy : C.oddTest C.y g) (hu : C.evenTest C.u g)
    (h₁ : C.π < b) (h₂ : b < C.u) : C.toll b ≤ g*C.demand b := by
  apply C.ceiling (C.real_gain hg ha hv hy) h₁ h₂
  apply (C.even_iff ?_ ?_).mpr hu
  · rw [sheet,taylor_eval,u,sub_add_cancel]
    exact C.four.zero _ _ (by decide) (by decide)
  rw [Xw,taylor_eval,u,sub_add_cancel]
  exact C.four.sign true

open SPR.General

/-- Read all rows in the same physical or reversed chart. -/
theorem extract {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : (direct d || reciprocal d) = true) : Nonempty Layout := by
  rcases Bool.or_eq_true_iff.mp h with hl | hr
  · exact direct_chart R hl
  exact reciprocal_chart R hr

end
end SPR.N9.FreePin.Layout
