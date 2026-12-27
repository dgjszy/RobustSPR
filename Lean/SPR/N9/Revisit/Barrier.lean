import SPR.N9.Revisit.Value

/-!
# Strict upper pressure from the two original contacts
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

theorem vneg : C.multiplier C.v < 0 :=
  mul_neg_of_neg_of_pos (C.minus _ (C.iK.trans C.Kv) (C.vd.trans (C.dx.trans C.xk)))
    (mul_pos (sub_pos.mpr (C.cut_η.trans C.ηv)) C.zero_v)

theorem ypos : 0 < C.multiplier C.y :=
  mul_pos (C.far _ C.ny)
    (mul_pos (sub_pos.mpr (C.cut_η.trans (C.ηv.trans C.vy))) C.zero_y)

theorem cost_v : C.residual C.v < 0 := by
  rw [residual,C.up_four.1]
  exact mul_neg_of_neg_of_pos C.vneg (mul_pos C.Xpos (C.Wpos _ C.zero_v))

theorem cost_y : 0 < C.residual C.y := by
  rw [residual,C.up_six.1]
  exact mul_pos C.ypos (mul_pos (neg_pos.mpr C.Vneg) (C.Wpos _ C.zero_y))

/-- Any strict interval would allow the simultaneous crossing, so its endpoints reverse. -/
theorem barrier : C.rate C.v ≤ C.rate C.y := by
  by_contra! h
  have hf := C.upper_floor C.cost_v
  obtain ⟨g,hl,hu⟩ := exists_between (max_lt hf h)
  obtain ⟨ho,hy⟩ := max_lt_iff.mp hl
  refine C.blocked (C.old_pos.trans ho) ⟨C.lower_test ho.le,?_,?_⟩
  · rw [C.read_rate]
    exact sub_neg.mpr ((lt_div_iff_of_neg C.cost_v).mp hu)
  rw [C.read_rate]
  exact sub_neg.mpr ((div_lt_iff₀ C.cost_y).mp hy)

theorem premium : C.oldRate C.v < C.rate C.v ∧ C.rate C.y < C.oldRate C.y := by
  have he : C.base.eval C.y < 0 := C.signy
  rw [C.read_old _ (C.cut_η.trans (C.ηv.trans C.vy))] at he
  exact ⟨C.upper_floor C.cost_v,(div_lt_iff₀ C.cost_y).mpr (sub_neg.mp he)⟩

end Layout

end
end SPR.N9.Relocate
