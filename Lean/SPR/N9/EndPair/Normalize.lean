import SPR.N9.EndPair.Fall

/-!
# Cancel exactly the same scale in the physical quotient
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open Pencil

set_option maxHeartbeats 650000 in
theorem price_form [Trail (route C.late)] (N : Node C.M) (h : N.T⁻¹ ≤ C.f) :
    Middle.quot C.M N = C.scale * C.free N.T⁻¹ / C.pair N.T⁻¹ := by
  have a := C.fl
  have b := C.fh
  have c := C.fO
  have d := C.fY
  have fp := C.xp 5 (by decide)
  have hl := fp.trans a
  have hh := fp.trans b
  have ho := fp.trans c
  have hy := fp.trans d
  have hd := fp.trans C.fd
  have hj := fp.trans C.fj
  have hn := fp.trans C.fN
  have hw := ho.trans C.OW
  have hz := hl.trans C.lz
  have aux (r : ℝ) (hr : 0 < r⁻¹) : N.B r = (r⁻¹ - N.T⁻¹)/r⁻¹ := by
    simpa only [inv_inv] using C.factor_B N _ hr
  unfold Middle.quot
  rw [aux _ hz,aux _ hj,aux _ hd,aux (Pencil.E C.M).ρ hw,aux (Pencil.E C.M).π hn,aux _ hl,aux _ hh,aux (Pencil.H C.M).α ho,aux (Pencil.H C.M).i hy]
  change ((C.z-N.T⁻¹)/C.z * ((C.j-N.T⁻¹)/C.j) * ((C.d-N.T⁻¹)/C.d) *
    ((C.W-N.T⁻¹)/C.W) * ((C.N-N.T⁻¹)/C.N)) /
    ((C.l-N.T⁻¹)/C.l * ((C.h-N.T⁻¹)/C.h) * ((C.O-N.T⁻¹)/C.O) * ((C.Y-N.T⁻¹)/C.Y)) = _
  have := sub_pos.mpr (h.trans_lt C.fd)
  have := sub_pos.mpr (h.trans_lt a)
  have := sub_pos.mpr (h.trans_lt b)
  have := sub_pos.mpr (h.trans_lt c)
  have := sub_pos.mpr (h.trans_lt d)
  unfold free pair scale
  field_simp

end Chart

end
end SPR.N9.EndPair
