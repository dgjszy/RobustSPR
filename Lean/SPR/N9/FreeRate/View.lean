import SPR.N9.FreeRate.Scale
import SPR.N9.FreePin.Extract
import SPR.N9.Width115.Both

/-!
# Real pivot from the second odd root through the second even root
-/

noncomputable section
namespace SPR.N9.FreeRate

open Terminal

/-- Keep the entire chart while choosing the common origin of the last five tests. -/
structure View where
  C : FreePin.Layout
  w : ℝ
  left : C.ξ ≤ w
  right : w ≤ C.i

namespace View
variable (V : View)

theorem wK : V.w < V.C.K := V.right.trans_lt V.C.iK
theorem wv : V.w < V.C.v := V.wK.trans V.C.Kv
theorem wx : V.w < V.C.x := V.wv.trans (V.C.vd.trans V.C.dx)

def unit := (V.C.x - V.w)⁻¹
def coord (t : ℝ) := V.unit * (t - V.w)
theorem up : 0 < V.unit := inv_pos.mpr (sub_pos.mpr V.wx)
theorem mono : StrictMono V.coord :=
  fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right h _) V.up
theorem at_x : V.coord V.C.x = 1 := inv_mul_cancel₀ (sub_pos.mpr V.wx).ne'
theorem at_w : V.coord V.w = 0 := by simp [coord]

abbrev A := V.coord V.C.K
abbrev k := V.coord V.C.k
abbrev n := V.coord V.C.n
abbrev N := V.coord V.C.N
abbrev y := V.coord V.C.y
abbrev v := V.coord V.C.v
abbrev h := V.coord V.C.h
abbrev τ := V.unit * V.w
abbrev m := 1 - V.v

theorem Ap : 0 < V.A := V.at_w ▸ V.mono V.wK
theorem Av : V.A < V.v := V.mono V.C.Kv
theorem v1 : V.v < 1 := (V.mono (V.C.vd.trans V.C.dx)).trans_eq V.at_x
theorem oneK : 1 < V.k := V.at_x.symm.trans_lt (V.mono V.C.xk)
theorem kh : V.k < V.h := V.mono V.C.kh
theorem hn : V.h < V.n := V.mono V.C.hn
theorem kn : V.k < V.n := V.kh.trans V.hn
theorem ny : V.n < V.y := V.mono V.C.ny
theorem mp : 0 < V.m := sub_pos.mpr V.v1

def axis := V.C.ok.physical false
def raw := V.w + V.C.zero
theorem lower : V.axis.i ≤ V.raw := sub_le_iff_le_add.mp V.left
theorem upper : V.raw < V.axis.k := lt_sub_iff_add_lt.mp V.wK

def pair := (ofAxis V.axis V.lower V.upper).scale V.up

theorem map (t : ℝ) : V.coord (t - V.C.zero) = V.unit * (t - V.raw) := by
  unfold coord raw
  ring

theorem pair_k : V.pair.k = V.k := (V.map _).symm
theorem pair_n : V.pair.n = V.n := (V.map _).symm
theorem pair_N : V.pair.N = V.N := (V.map _).symm
theorem pair_τ : V.pair.τ = V.τ := by
  change V.unit * (V.raw - V.C.zero) = _
  rw [raw,add_sub_cancel_right]
theorem pair_A : V.pair.k - V.pair.K = V.A := by
  change V.unit * (V.axis.γ - V.raw) - V.unit * (V.axis.γ - V.axis.k) =
    V.coord (V.axis.k - V.C.zero)
  rw [map]
  ring

theorem room : V.n + V.pair.r ≤ V.N := by
  rw [← V.pair_n,← V.pair_N]
  change V.unit * (V.axis.δ - V.raw) + V.unit * V.axis.opening ≤ V.unit * (V.axis.n - V.raw)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (axis_room V.axis V.lower V.upper) V.up.le

end View

end SPR.N9.FreeRate
end
