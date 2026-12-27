import SPR.N9.SecantPins.Joint

/-!
# Remove the opening pin from the width obstruction
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def firstRate :=
  ((C.F false).eval C.v * (C.F true).eval C.v * C.W false C.v) /
    (-(C.strip.eval C.v * ((C.v-C.ρ)*C.v)) * C.W true C.v)

def lastRate :=
  (-(C.H false).eval C.y * (C.H true).eval C.y * C.W true C.y) /
    (C.strip.eval C.y * ((C.y-C.ρ)*C.y) * C.W false C.y)

theorem shift_first :
    firstRate C = C.rate C.v * ((C.v-C.cutPoint)/(C.v-C.ρ)) := by
  have hv := C.minus _ (C.iK.trans C.Kv) (C.vd.trans (C.dx.trans C.xk))
  have hn := sub_pos.mpr (C.cut_η.trans C.ηv)
  have hr := sub_pos.mpr (ρv C)
  have hp := C.zero_v
  have hw := C.Wpos true C.zero_v
  rw [firstRate,C.v_eq,Layout.multiplier]
  have hh := hv.ne
  field_simp

theorem shift_last :
    lastRate C = C.rate C.y * ((C.y-C.cutPoint)/(C.y-C.ρ)) := by
  have hy := C.far C.y C.ny
  have hn := sub_pos.mpr (C.cut_η.trans (C.ηv.trans C.vy))
  have hr := sub_pos.mpr ((ρv C).trans C.vy)
  have hp := C.zero_y
  have hw := C.Wpos false C.zero_y
  rw [lastRate,C.y_eq,Layout.multiplier]
  field_simp

theorem ordered : firstRate C ≤ lastRate C := by
  have hv := (C.old_pos.trans C.premium.1).trans_le C.barrier
  have h := sub_pos.mpr (ρv C)
  have h' := sub_pos.mpr ((ρv C).trans C.vy)
  rw [shift_first,shift_last]
  apply (mul_le_mul_of_nonneg_right C.barrier
    (div_pos (sub_pos.mpr (C.cut_η.trans C.ηv)) h).le).trans
  apply mul_le_mul_of_nonneg_left _ hv.le
  rw [div_le_div_iff₀ h h']
  have hk : C.ρ ≤ C.cutPoint := le_max_right _ _
  linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_pos.mpr C.vy).le]

end
end SPR.N9.SecantPins
