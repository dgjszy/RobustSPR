import SPR.N9.ProjectedGap.Guard
import SPR.N9.ProjectedGap.Bound
import SPR.N9.ArcPair.Transfer

/-!
# Bounding the two inputs of the projected tests using just marked locations
and weak roots
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open SPR.N8 Terminal Terminal.Frame ProjectedGap
variable (C : Layout) {w q₀ : ℝ}

def weakWeight := ((C.c - C.z) / (C.b - C.z)) ^ 2
def weakReach (q : ℝ) := reach C.weakWeight q (C.x - C.z)
def weakCap (q : ℝ) :=
  min C.b (C.z + (C.a - C.z) * q / (C.weakWeight * (q - (C.x - C.z))))
def weakMass := (C.r - C.z) * (C.s - C.z) / ((C.c - C.z) * (C.a - C.z))

theorem short_last (hw : 0 < w) (he : w ^ 2 ≤ (C.j - C.h) * (C.j - C.y)) :
    C.j - C.z + 2 * w < C.q - C.z := by
  have hl : w ^ 2 ≤ C.lengthH * C.lengthM := by
    simpa only [lengthH, lengthM, j, h, y, sub_sub_sub_cancel_right] using he
  have ha := C.terminal_readings
  have hk := ha.keep hw
    (hl.trans (mul_le_mul_of_nonneg_left C.gap_compare.le ha.first_pos.le))
  have ht := ha.step
  have hp := ha.left
  suffices 2 * w < C.sevenH.t - C.D.w 7 by
    unfold q j
    linarith only [this]
  by_contra! hh
  linarith only [hk, mul_le_mul_of_nonneg_left hh hp.le, mul_lt_mul_of_pos_right ht hw,
    mul_le_mul_of_nonneg_right hh hw.le]

theorem weak_bounds (hx : C.x - C.z < q₀) (hq : q₀ ≤ C.q - C.z) :
    0 < q₀ - C.weakWeight * (q₀ - (C.x - C.z)) ∧ q₀ < C.weakReach q₀ ∧
      C.weakReach q₀ < C.lastReach ∧ C.η ≤ C.weakCap q₀ ∧ C.paidMass < C.weakMass := by
  have ha := sub_pos.mpr (C.zr.trans C.ra)
  have hb := sub_pos.mpr (C.zr.trans (C.ra.trans (C.aρ.trans (C.ρη.trans C.ηb))))
  obtain ⟨hp, hw, hg⟩ := roots ha (sub_lt_sub_right C.aρ C.z) (sub_lt_sub_right C.ρη C.z)
    hb (sub_lt_sub_right C.bc C.z) (sub_lt_sub_right C.cπ C.z)
  have hc := C.reach_bound.1
  rw [show C.q - C.x = C.q - C.z - (C.x - C.z) by ring] at hc
  have hz := C.zr.trans (C.early_order.1.trans (C.strictCS.trans (C.strictSD.trans C.dx)))
  obtain ⟨h₀, h₁, h₂, h₃⟩ := relax_head (sub_pos.mpr hz) hx hq hp hw hg hc
  refine ⟨h₁, h₂, h₃, le_min C.ηb.le ?_,?_⟩
  · unfold weakWeight
    rw [← sub_le_iff_le_add', le_div_iff₀ (mul_pos (zero_lt_one.trans hw) (sub_pos.mpr hx))]
    rw [div_mul_eq_mul_div, div_lt_iff₀ ha] at h₀
    linarith only [h₀]
  · have hs := C.zr.trans (C.early_order.1.trans C.strictCS)
    exact div_lt_div_of_pos_left (mul_pos (sub_pos.mpr C.zr) (sub_pos.mpr hs))
      (mul_pos (sub_pos.mpr (C.zr.trans C.early_order.1)) ha)
      (mul_lt_mul_of_pos_left (sub_lt_sub_right (C.aρ.trans C.ρη) _)
        (sub_pos.mpr (C.zr.trans C.early_order.1)))

end
end SPR.N9.FreePin.Layout
