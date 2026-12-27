import SPR.N9.LinePrice.Three
import SPR.N9.LinePrice.Physical
import SPR.N9.Pair115.Slope

/-!
# Both genuine readings of the same upper quadratic
-/

namespace SPR.N9.Twelve.Frame.Live
noncomputable section
open SPR.N8

variable {D : Frame} (h : D.Live)
include h

theorem upper_reads : 0 < D.L.val D.r ∧ 0 < D.L.val D.s := by
  rw [h.read_r, h.read_s, D.settled, D.settled D.s]
  exact ⟨mul_pos (mul_pos D.pp (D.moved_pos.trans D.rising_cost)) D.last_r_pos,
    mul_pos (mul_pos D.pp D.moved_pos)
      (mul_pos (mul_pos D.s_positive (sub_pos.mpr D.snu)) (sub_pos.mpr D.sj'))⟩

end
end SPR.N9.Twelve.Frame.Live

namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8
variable (C : Chart)

/-- Both Single words now have the three-leg bound in the genuine orientation. -/
theorem two_prices (hs : C.row = 6) :
    (C.a - C.τ) * (C.b - C.τ) * (C.m - C.τ) <
      2 * ((C.a - C.r) * (C.b - C.r) * (C.m - C.r)) ∧
    (C.a - C.τ) * (C.b - C.τ) * (C.m - C.τ) <
      2 * ((C.a - C.s) * (C.b - C.s) * (C.m - C.s)) := by
  obtain ⟨L, hv, hu⟩ := C.real_live hs
  obtain ⟨N, hn⟩ := C.lowerFactor
  let D := C.pricing hs L N hu hn
  have hw : D.X C.r = 0 := by
    change (C.r - C.r) * _ * _ * _ = 0
    simp
  have hx : D.X C.s = 0 := by
    change _ * (C.s - C.s) * _ * _ = 0
    simp
  have h₁ : 0 < D.L C.r := mul_pos (C.lp _ _) hv.upper_reads.1
  have h₂ : 0 < D.L C.s := mul_pos (C.lp _ _) hv.upper_reads.2
  have hr := C.ra.trans (C.ab.trans (C.bc.trans (C.cd.trans C.dx)))
  exact ⟨D.three C.τr hr hw h₁ ((C.width true).mono C.τp.le C.τr.le),
    D.three C.τs (C.sd.trans C.dx) hx h₂ ((C.width true).mono C.τp.le C.τs.le)⟩

end
end SPR.N9.Pole44.Chart
