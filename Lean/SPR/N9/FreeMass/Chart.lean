import SPR.N9.FreeAnchor.Return
import SPR.N9.FreeMass.Moved
import SPR.N9.Fifth115.Free

/-!
# Both endpoint charts use the actual leading ratio and the same ordinary width
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def oddAxis := C.ok.physical false
def oddGap := C.ξ - C.η - C.ω
def oddRoom := C.k - C.K - C.oddGap
def oddMass := (C.K - C.z) ^ 2 + (C.K - C.z) * (C.ξ - C.z) + (C.ξ - C.z) ^ 2

theorem zη : C.z < C.η := C.za.trans C.aη
theorem zξ : C.z < C.ξ := C.zη.trans C.ηξ
theorem zi : C.z < C.i := C.zξ.trans (C.ξπ.trans C.πi)
theorem zK : C.z < C.K := C.zi.trans C.iK
theorem zv : C.z < C.v := C.zK.trans C.Kv
theorem ωz : C.ω < C.z := C.ωα.trans C.αz
theorem vk : C.v < C.k := C.vd.trans (C.dx.trans C.xk)
theorem kn : C.k < C.n := C.kh.trans C.hn
theorem nN : C.n < C.N := C.ny.trans (C.yj.trans (C.jp.trans C.pN))

theorem map_gap : C.oddAxis.gap = C.oddGap := by
  change C.zero + C.oddAxis.i - C.oddAxis.ρ - C.oddAxis.π =
    C.oddAxis.i - C.zero - (C.oddAxis.π - C.zero) - (C.oddAxis.ρ - C.zero)
  ring

theorem map_room : C.oddAxis.opening = C.oddRoom := by
  rw [Width115.Axis.opening,C.map_gap]
  change C.oddAxis.γ - C.oddAxis.k - C.oddGap =
    C.oddAxis.γ - C.zero - (C.oddAxis.k - C.zero) - C.oddGap
  ring

theorem from_axis (t a : ℝ) : t - (a + C.zero) = t - C.zero - a := by ring

theorem map_mass : C.oddAxis.squareMass (C.z + C.zero) = C.oddMass := by
  rw [Width115.Axis.squareMass,C.from_axis,C.from_axis C.oddAxis.i]
  rfl

theorem map_three :
    C.oddAxis.three (C.z + C.zero) = C.N - C.z + (C.K - C.z) + (C.ξ - C.z) := by
  rw [Width115.Axis.three,C.from_axis,C.from_axis C.oddAxis.k,C.from_axis C.oddAxis.i]
  rfl

theorem map_bill :
    C.oddAxis.accountGap = C.oddRoom * (C.n - C.K - C.oddGap) := by
  rw [Width115.Axis.accountGap,C.map_room,C.map_gap]
  change _ = C.oddRoom * (C.oddAxis.δ - C.zero - (C.oddAxis.k - C.zero) - C.oddGap)
  ring

theorem map_excess :
    C.oddAxis.n - C.oddAxis.δ - C.oddAxis.opening = C.N - C.n - C.oddRoom := by
  rw [C.map_room]
  change _ = C.oddAxis.n - C.zero - (C.oddAxis.δ - C.zero) - C.oddRoom
  ring

theorem origin_lo : 0 < C.z + C.zero := add_pos C.zpos C.pos
theorem origin_hi : C.z + C.zero < C.oddAxis.i := lt_sub_iff_add_lt.mp C.zξ
theorem map_scale : C.oddAxis.p / C.oddAxis.g = C.fifthScale := rfl


end SPR.N9.FreePin.Layout
end
