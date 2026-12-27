import SPR.N9.Rebate.Price
import SPR.N9.Rebate.Cut

/-!
# First line of the coupled test for the self-reversing word
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

open Rebate

theorem hp' : 0 < L.ptr L.h := one_div_pos.mpr L.xhp
theorem hB' : L.ptr L.h < L.ptr L.B := one_div_lt_one_div_of_lt L.xBp L.xBh
theorem Bd' : L.ptr L.B < L.ptr L.d := one_div_lt_one_div_of_lt L.xdp L.xdB
theorem D1' : L.ptr L.d < 1 := (div_lt_one L.xdp).mpr L.x1d

def peak := L.x L.b + L.Z

theorem peak_lt : L.peak < 1 := by
  unfold peak
  linarith only [L.Z_small]

/-- Only the preferred reading carries this test. -/
theorem descent (g : L.preferred) :
    1 - L.ptr L.d < (1 - L.ptr L.h) * (L.ptr L.d - L.ptr L.B) *
      ((L.peak * (L.Z / (L.Z + (1 - L.ptr L.h * L.peak) * L.x L.ξ)) +
      (1 - 1 / L.surplus) * (1 / L.ptr L.h - L.x L.b)) / (1 - L.ptr L.B * L.peak)) :=
  discount L.shadow_pos (L.shadows g) L.shadow_ratio L.hp' L.hB' L.Bd' L.D1'
    L.xbp (L.xbξ.trans L.xξs) L.sZ L.peak_lt L.low_order (L.tilt_joint g)
    (L.at_bound L.hp' (L.hB'.trans (L.Bd'.trans L.D1')).le)

end
end SPR.N9.Residues.Row
