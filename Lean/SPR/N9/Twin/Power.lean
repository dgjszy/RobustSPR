import SPR.N9.Twin.Field
import SPR.N9.RatioCost.Paid

/-!
# The quartic odd-width reading is invariant under the last change of units
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost Twin
variable (L : Fan)

def oddScale := L.a ^ 4 / ((L.η - L.a) * (L.B - L.a) * (L.h - L.a) ^ 2)
theorem oddScale_pos : 0 < L.oddScale :=
  div_pos (pow_pos L.ap 4) (mul_pos (mul_pos (sub_pos.mpr L.aη) (sub_pos.mpr L.aB))
    (pow_pos (sub_pos.mpr L.aH) 2))

theorem norm_odd {t : ℝ} (ht : L.a < t) :
    Twin.odd L.E₀ L.B₀ L.H₀ L.offset (L.Y t) =
      L.core t * (L.h - t) ^ 2 / t ^ 4 * L.oddScale := by
  have ha := L.ap
  have hη := sub_pos.mpr L.aη
  have hb := sub_pos.mpr L.aB
  have hh := sub_pos.mpr L.aH
  have hx := sub_pos.mpr ht
  have hp := ha.trans ht
  have hs := sub_pos.mpr L.aA
  have he : L.Y t + L.offset = (L.A - L.a) * t / ((t - L.a) * L.a) := by
    rw [L.offset_eq,Y,span]
    field_simp
    ring
  rw [Twin.odd,he,core,oddScale]
  unfold E₀ B₀ H₀ Y
  field_simp
  ring

theorem odd_change : Twin.odd L.E₀ L.B₀ L.H₀ L.offset 1 <
    Twin.odd L.E₀ L.B₀ L.H₀ L.offset L.X₀ := by
  have ht := L.norm_odd L.aA
  rw [L.unit] at ht
  rw [ht,X₀,L.norm_odd L.aξ]
  exact mul_lt_mul_of_pos_right
    ((div_lt_div_iff₀ (pow_pos L.Ap 4) (pow_pos L.ξp 4)).mpr L.true_root) L.oddScale_pos

theorem panel_quartic (hs : 1 < L.σ) : Quartic (L.panel hs) := by
  change Twin.odd (L.trans.Y L.E₀) (L.trans.Y L.B₀) (L.trans.Y L.H₀) (L.trans.N L.offset) 1 <
    Twin.odd (L.trans.Y L.E₀) (L.trans.Y L.B₀) (L.trans.Y L.H₀) (L.trans.N L.offset)
      (L.trans.Y L.X₀)
  rw [← L.trans.one,shift_odd,shift_odd]
  exact L.odd_change

end
end SPR.N9.Bend.Fan
