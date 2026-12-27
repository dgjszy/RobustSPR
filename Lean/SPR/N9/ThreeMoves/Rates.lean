import SPR.N9.ThreeMoves.Opening

/-!
# Comparison of the three actual gains after the simultaneous shifts
-/
namespace SPR.N9.Relocate.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

theorem middle_gain {g : ℝ} (hg : 0 < g) (hu : C.oldRate C.v < g * C.multiplierRatio C.v) :
    (C.moved g 0 C.midCut).eval C.u < 0 := by
  rw [C.move_at C.ui.ne (C.ui.trans C.ik).ne (C.ui.trans (C.ik.trans C.kn)).ne]
  exact C.lower_test (hu.trans (mul_lt_mul_of_pos_left C.ratio_uv hg)).le

theorem upper_gain {g : ℝ} (hu : g * C.multiplierRatio C.v < C.rate C.v) :
    (C.moved g 0 C.midCut).eval C.v < 0 := by
  rw [C.move_at (C.iK.trans C.Kv).ne' (C.vd.trans (C.dx.trans C.xk)).ne
    (C.vγ.trans C.γn).ne,read_rate]
  exact sub_neg.mpr ((lt_div_iff_of_neg C.cost_v).mp hu)

theorem lower_gain {g : ℝ} (hl : C.rate C.y < g * C.multiplierRatio C.y) :
    (C.moved g 0 C.midCut).eval C.y < 0 := by
  rw [C.move_at (C.iK.trans (C.Kv.trans C.vy)).ne' (C.kn.trans C.ny).ne' C.ny.ne',read_rate]
  exact sub_neg.mpr ((div_lt_iff₀ C.cost_y).mp hl)

theorem pick_gain (h : C.rate C.y * C.multiplierRatio C.v <
    C.rate C.v * C.multiplierRatio C.y) :
    ∃ g, 0 < g ∧ C.oldRate C.v < g * C.multiplierRatio C.v ∧
        g * C.multiplierRatio C.v < C.rate C.v ∧ C.rate C.y < g * C.multiplierRatio C.y := by
  have h₁ := div_lt_div_of_pos_right C.premium.1 C.ratio_at_v
  have h₂ := (div_lt_div_iff₀ C.ratio_at_y C.ratio_at_v).mpr h
  obtain ⟨g,hl,hu⟩ := exists_between (max_lt h₁ h₂)
  obtain ⟨ho,hy⟩ := max_lt_iff.mp hl
  exact ⟨g,(div_pos C.old_pos C.ratio_at_v).trans ho,(div_lt_iff₀ C.ratio_at_v).mp ho,
    (lt_div_iff₀ C.ratio_at_v).mp hu,(div_lt_iff₀ C.ratio_at_y).mp hy⟩

end
end SPR.N9.Relocate.Layout
