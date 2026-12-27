import SPR.N9.Revisit.Old

/-!
# The central upper slope and its two lower competitors
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

def multiplier (x : ℝ) := C.strip.eval x * ((x-C.cutPoint)*x)
def residual (x : ℝ) := C.multiplier x * (C.sheet false true).eval x
def rate (x : ℝ) := C.second x / C.residual x

theorem read_rate (x g : ℝ) : (C.trial C.cutPoint g 0).eval x =
    C.second x - g * C.residual x := by
  rw [C.trial_read,residual,multiplier]
  ring

theorem read_old (x : ℝ) (hx : C.cutPoint < x) : C.base.eval x =
    C.second x - C.oldRate x * C.residual x := by
  have ha := sub_pos.mpr hx
  have hp := C.cut_pos.trans hx
  rw [C.base_read,oldRate,residual,multiplier]
  field_simp
  ring

theorem lower_test {g : ℝ} (hg : C.oldRate C.v ≤ g) :
    (C.trial C.cutPoint g 0).eval C.u < 0 := by
  have ha := C.cut_η.trans C.ηu
  have hu := C.plus C.u (C.αρ.trans (C.ρη.trans C.ηu)) C.ui
  have hp : 0 ≤ C.residual C.u := mul_nonneg
    (mul_pos hu (mul_pos (sub_pos.mpr ha) C.zero_u)).le (C.nonneg _ C.zero_u)
  have he : C.base.eval C.u < 0 := C.signu
  rw [C.read_old _ ha] at he
  rw [C.read_rate]
  exact lt_of_le_of_lt (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (C.old_lt.le.trans hg) hp) _) he

theorem upper_floor (hv : C.residual C.v < 0) : C.oldRate C.v < C.rate C.v := by
  have he : C.base.eval C.v < 0 := C.signv
  rw [C.read_old _ (C.cut_η.trans C.ηv)] at he
  exact (lt_div_iff_of_neg hv).mpr (sub_neg.mp he)

end Layout

end
end SPR.N9.Relocate
