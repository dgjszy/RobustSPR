import SPR.N9.Trim.Thin

/-!
# Track the first lower-even zero under translation
-/
namespace SPR.N9.Trim
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {d : Pattern} {x c r : ℝ}

theorem earliest (H : Reference K b) {t : ℝ} (hz : (edge K false false).eval t = 0) :
    start H ≤ t := by
  rw [root_value H.stable] at hz
  have he := (mul_eq_zero.mp hz).resolve_left (edge_lead H.stable _ _).ne'
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp he
  rw [sub_eq_zero.mp hj]
  exact least H _ _ _

theorem Cut.same (h : Cut K x) (H : Reference K b) :
    start (h.ref H) = start H := by
  apply le_antisymm
  · apply earliest
    rw [h.low]
    exact root_eval _ _ _ _
  apply earliest
  rw [← h.low]
  exact root_eval _ _ _ _

theorem first (H : Reference K b) (V : Reference J f)
    (he : edge J false false = taylor c (edge K false false)) :
    start V + c = start H := by
  have hz : (edge J false false).eval (start V) = 0 := root_eval _ _ _ _
  rw [he,taylor_eval] at hz
  refine le_antisymm (le_sub_iff_add_le.mp (earliest V ?_)) (earliest H hz)
  rw [he,taylor_eval,sub_add_cancel]
  exact root_eval _ _ _ _

end
end SPR.N9.Trim
