import SPR.N9.TwoSides.Ends
import SPR.N9.Angle115.Physical

/-!
# Keeping both endpoint costs in the two physical layouts
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open SPR.N8

variable (D : Frame)

/-- One drop of the four late factors. The endpoint distances are complementary. -/
structure EndCosts (o : ℝ) : Prop where
  strict : D.payAt o D.b < D.payAt o D.a
  left : (D.b - D.η) * (D.payAt o D.a - D.payAt o D.b) ≤
    (D.b - D.a)^2 * D.roomAt o D.a
  right : (D.η - D.a) * (D.payAt o D.a - D.payAt o D.b) ≤
    (D.b - D.a)^2 * D.roomAt o D.b

namespace Live
variable {D} (h : D.Live)

include h in
theorem end_costs {o : ℝ} (hp : 0 ≤ o) (ho : o < D.a) : D.EndCosts o := by
  have h₀ := D.aρ.trans D.ρη
  refine ⟨D.price_falls hp ho D.ab' le_rfl, ?_, ?_⟩
  · rw [sq]
    exact h.left_half hp ho le_rfl h₀.le
  rw [sq]
  exact h.right_half hp ho D.ηb.le le_rfl

end Live

namespace EndCosts
variable {D} {o : ℝ} (h : D.EndCosts o)
include h

theorem both_positive : 0 < D.roomAt o D.a ∧ 0 < D.roomAt o D.b := by
  have hf := sub_pos.mpr h.strict
  have ha := (mul_pos (sub_pos.mpr D.ηb) hf).trans_le h.left
  have hb := (mul_pos (sub_pos.mpr (D.aρ.trans D.ρη)) hf).trans_le h.right
  exact ⟨pos_of_mul_pos_right ha (sq_nonneg _),pos_of_mul_pos_right hb (sq_nonneg _)⟩

end EndCosts
end
end SPR.N9.Twelve.Frame

namespace SPR.N9
noncomputable section
open SPR.N8

theorem Pole44.Chart.both_sides (C : Pole44.Chart) (hs : C.row = 6) :
    ∃ L, let D := C.capture hs L
      D.Live ∧ D.EndCosts 0 ∧ D.EndCosts D.τ := by
  obtain ⟨L, hv, _⟩ := C.real_live hs
  let D := C.capture hs L
  exact ⟨L,hv,hv.end_costs le_rfl D.athe,hv.end_costs (D.αp.trans D.ατ).le D.τa⟩

theorem FreePin.Layout.both_sides (M : FreePin.Layout) :
    ∃ L, let D := M.moved L
      D.Live ∧ D.EndCosts 0 ∧ D.EndCosts D.τ := by
  obtain ⟨T,hT⟩ := M.obtain_tail
  obtain ⟨L,hv,_⟩ := hT.compare
  let D := M.moved L
  exact ⟨L,hv,hv.end_costs le_rfl D.athe,hv.end_costs (D.αp.trans D.ατ).le D.τa⟩

end
end SPR.N9
