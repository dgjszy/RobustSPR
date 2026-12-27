import SPR.N9.PairCap.Scalar
import SPR.N9.ThirdCost.Physical

/-!
# Reading the joint bound on the original charts

All three lengths use the same first contact as origin.
The fifth position is absent from the resulting comparison once a
lower estimate of its charge is supplied.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open Real
variable (D : Frame)

/-- Joint distance test. It does not assume k < h. -/
def PairTest (K : ℝ) : Prop :=
  √((D.h - D.d) * (D.k - D.d)) +
    √((1 - D.mass / K) * ((D.h - D.τ) * (D.k - D.τ))) < D.d - D.τ

namespace Retained
variable {D} {F : D.Fifth} (h : D.Retained F) {K : ℝ}
include h

theorem normalized (hp : 0 < K) (hk : K ≤ F.headFloor) :
    F.fraction D.h * F.fraction D.k < D.mass / K * F.fraction D.d := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hp]
  have hx := mul_le_mul_of_nonneg_right hk
    (mul_pos (F.fraction_pos F.vh) (F.fraction_pos (F.vb.trans D.βk))).le
  exact (by simpa only [mul_assoc,mul_left_comm,mul_comm] using
    hx.trans_lt (by simpa only [mul_assoc] using h.pole :
      F.headFloor * (F.fraction D.h * F.fraction D.k) < D.mass * F.fraction D.d))

theorem test (hm : D.mass ≤ K) (hk : K ≤ F.headFloor) : D.PairTest K := by
  have hp := D.mass_pos.trans_le hm
  have hn := h.normalized hp hk
  have he := PairCap.coupled (sub_pos.mpr F.tv) (sub_lt_sub_right F.vd D.τ)
    (sub_lt_sub_right (D.dx.trans (D.xβ.trans D.βh)) D.τ)
    (sub_lt_sub_right (D.dx.trans (D.xβ.trans D.βk)) D.τ)
    ((div_le_one hp).mpr hm) (by simpa only [sub_sub_sub_cancel_right] using! hn)
  simpa only [PairTest, sub_sub_sub_cancel_right] using he

theorem limit (hm : D.mass ≤ K) (hk : K ≤ F.headFloor) (he : D.k ≤ D.h) :
    (1 + √(1 - D.mass / K)) * (D.k - D.τ) < 2 * (D.d - D.τ) := by
  have hp := D.mass_pos.trans_le hm
  apply PairCap.smaller (sub_pos.mpr F.tv) (sub_lt_sub_right F.vd D.τ)
    (sub_lt_sub_right (D.dx.trans (D.xβ.trans D.βk)) D.τ)
    (sub_le_sub_right he D.τ) ((div_le_one hp).mpr hm)
  simpa only [sub_sub_sub_cancel_right] using! h.normalized hp hk

end Retained
end
end SPR.N9.Twelve.Frame

namespace SPR.N9
noncomputable section
open SPR.N8 Real

theorem Pole44.Chart.pair_test (C : Pole44.Chart) (hs : C.row = 6) {L : Twin.Pair}
    (hv : (C.capture hs L).Live) :
    let D := C.capture hs L
    let K := D.earlyHead C.w D.leastFifth
    C.s < D.leastFifth → D.mass ≤ K →
      D.PairTest K ∧ (1 + √(1 - D.mass / K)) * (C.k - C.τ) < 2 * (C.d - C.τ) := by
  intro D K hz hm
  obtain ⟨hl,hu⟩ := C.fifth_range hs hv
  have he := ((C.realFifth hs L).first_slide C.ws C.wξ hz hl hu).2.le
  have hn := C.retained hs hv
  exact ⟨hn.test hm he, hn.limit hm he (C.ky.trans C.yh).le⟩

theorem FreePin.Layout.pair_test (M : FreePin.Layout) {L : Twin.Pair}
    (hv : (M.moved L).Live) :
    let D := M.moved L
    let K := (M.realFifth L).headFloor
    D.mass ≤ K → D.PairTest K := fun hm => (M.retained hv).test hm le_rfl

end
end SPR.N9
