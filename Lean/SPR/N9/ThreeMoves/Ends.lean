import SPR.N9.ThreeMoves.Transfer

/-!
# Transfer across the early and late true roots
-/
namespace SPR.N9.Relocate.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

theorem ratio_after {t : ℝ} (ht : C.n < t) : 0 < C.multiplierRatio t := by
  have hk := C.kY.trans (C.Yn.trans ht)
  have hK := C.Kv.trans (C.vd.trans (C.dx.trans (C.xk.trans hk)))
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr hK) (sub_pos.mpr (C.iK.trans hK)))
    (div_pos (sub_pos.mpr (C.xk.trans hk)) (sub_pos.mpr hk)))
    (div_pos (sub_pos.mpr (C.γn.trans ht)) (sub_pos.mpr ht))

theorem kn : C.k < C.n := C.kY.trans C.Yn

variable {g e t : ℝ} (hg : 0 < g) (he : 0 < e)
include hg he

theorem transfer_early {a : ℝ} {s : Bool} (ha : 0 ≤ a) (hi : a < C.i)
    (hs : C.second a = 0) (ht : a ≤ t ∧ t ≤ C.cutPoint ∨ C.cutPoint ≤ a ∧ t ≤ a)
    (hb : Signed s ((C.trial t e e).eval a)) :
    Signed s ((C.moved g e t).eval a) :=
  C.move_sign hg he ha hi.ne (hi.trans C.ik).ne (hi.trans (C.ik.trans C.kn)).ne
    (C.ratio_before hi) hs ht hb

theorem transfer_mid {a : ℝ} (ht : 0 < t) (hu : t ≤ C.cutPoint)
    (ha : C.η < a) (hi : a < C.i)
    (hs : C.second a = 0) (hb : C.base.eval a < 0) :
    (C.moved g e t).eval a < 0 := by
  have hv := hi.trans (C.iK.trans C.Kv)
  have he' := hu.trans_lt C.cut_η
  exact C.transfer_early (s := false) hg he (C.zero_η.trans ha).le hi hs
    (.inr ⟨(C.cut_η.trans ha).le,(he'.trans ha).le⟩)
    (C.late_pair ht he' he he ha (hv.trans (C.vy.trans C.yO)) hs hb)

theorem transfer_late {a : ℝ} (ht : 0 < t) (hu : t ≤ C.cutPoint)
    (ha : C.n < a) (ho : a < C.O)
    (hs : C.second a = 0) (hb : C.base.eval a < 0) :
    (C.moved g e t).eval a < 0 := by
  have hη := C.ηi.trans (C.ik.trans (C.kn.trans ha))
  have hl := hu.trans_lt C.cut_η
  exact C.move_sign (s := false) hg he (C.zero_η.trans hη).le
    (C.ik.trans (C.kn.trans ha)).ne' (C.kn.trans ha).ne' ha.ne'
    (C.ratio_after ha) hs (.inr ⟨(C.cut_η.trans hη).le,(hl.trans hη).le⟩)
    (C.late_pair ht hl he he hη ho hs hb)

end
end SPR.N9.Relocate.Layout
