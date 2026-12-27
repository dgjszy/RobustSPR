import SPR.N9.PinCone.Chord
import SPR.N9.TailQuad.Nodes

/-!
# A test of the fourth and fifth pins against both final pins

The two spectra here are the actual spectra from the physical chart.
The strict support line is shared by every test point, and the discounted
chord uses the two weak roots surrounding the middle root.
-/
namespace SPR.N9.FreePin.Layout
open Polynomial Shift Set PinCone
noncomputable section

variable (M : Layout)

abbrev band := Ioo 0 M.seven.t

def meter (J : ℝ[X]) := ratio J M.seven.t M.sevenH.t

theorem hh_mem : M.D.w 6 ∈ M.band :=
  ⟨M.ok.wpos 6 (by decide) (by decide),
    M.seven.left 6 (by decide) (by decide)⟩

/-- The early and late pairs and the common supporting slope. -/
structure Crossing (J K : ℝ[X]) : Prop where
  early : PinCone.Pair (M.D.Q false false) J M.four.t M.fourH.t
  late : PinCone.Pair (M.D.Q false true) K M.seven.t M.sevenH.t
  same : Rising M.D J M.seven.t M.sevenH.t

theorem crossing : ∃ J K, M.Crossing J K := by
  obtain ⟨J,hJ⟩ := PinCone.pair (M.ok.sheet false false) M.four.pos M.order_uv
    (M.four.zero _ _ (by decide) (by decide)) (M.fourH.zero _ _ (by decide) (by decide))
  obtain ⟨K,hK⟩ := PinCone.pair (M.ok.sheet false true) M.seven.pos M.order_pq
    (M.seven.zero _ _ (by decide) (by decide)) (M.sevenH.zero _ _ (by decide) (by decide))
  have ep := M.order_vx.trans (M.order_xy.trans M.order_yp)
  exact ⟨J,K,hJ,hK,rising M.ok hJ hK M.order_pq (M.sevenH.right 8 (by decide) (by decide))
    ⟨M.four.left 4 (by decide) (by decide),M.order_uv.trans ep⟩
    ⟨M.fourH.left 4 (by decide) (by decide),ep⟩⟩

namespace Crossing
variable {M} {J K : ℝ[X]} (hc : M.Crossing J K)
include hc

theorem support : PinCone.price M.D true < M.meter J (M.D.w 6) ∧
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ M.band, t ≠ M.D.w 6 →
      M.meter J (M.D.w 6) + (t - M.D.w 6) * d < M.meter J t :=
  hc.same.support M.hh_mem

theorem physical (t : ℝ) (ht : M.fourH.t < t) :
    M.meter J t = (M.D.Q false false).eval t /
      (square M.four.t M.fourH.t t * square M.seven.t M.sevenH.t t) := by
  rw [hc.early.read]
  have ha : 0 < square M.four.t M.fourH.t t :=
    sq_pos_of_ne_zero (mul_pos (sub_pos.mpr (M.order_uv.trans ht)) (sub_pos.mpr ht)).ne'
  exact (mul_div_mul_left _ _ ha.ne').symm

theorem chord {x : ℝ} (hs : 0 < x) (hh : x < M.D.w 6) :
    let g := M.meter J
    let h := M.D.w 6
    let j := M.D.w 7
    let p := M.seven.t
    g x < g h ∧ g h < g j ∧
      (p-x) * (g h - g x) * (j-h) ≤ (p-j) * (g j - g h) * (h-x) :=
  hc.same.chord hs hh (M.ok.mono 6 7 (by decide) (by decide) (by decide))
    (M.seven.left 7 (by decide) (by decide))

end Crossing
end
end SPR.N9.FreePin.Layout
