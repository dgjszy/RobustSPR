import SPR.N9.Middle66.Cover

/-!
# The actual even width at the low weak root
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

def load (L : Frame) := (L.h-L.r)*(L.h-L.s)*L.E.eval L.h

theorem hpos (L : Frame) : 0 < L.h := L.ypos.trans L.yh
theorem vh (L : Frame) : L.v < L.h := L.vy.trans L.yh
theorem load_pos (L : Frame) : 0 < load L :=
  mul_pos (mul_pos (sub_pos.mpr (L.rv.trans (vh L))) (sub_pos.mpr (L.sv.trans (vh L))))
    (L.even.pos _ (hpos L))

theorem available {x : ℝ} (hx : L.h < x) (hl : x < L.l) :
    (x-L.r)*(x-L.s)*L.E.eval L.h*((x-L.h)*(L.l-x)) ≤ L.S.eval x := by
  have hv := (vh L).trans hx
  have h := (L.ok.sheet true false).nonneg x (L.vpos.trans hv).le
  have he' : (L.D.Q true false).eval x = L.S.eval x-L.density x*L.f x :=
    L.strip (L.vpos.trans hv) false
  rw [he'] at h
  have h₁ := L.even.mono (hpos L).le hx.le
  have ht := mul_pos (sub_pos.mpr (L.rv.trans hv)) (sub_pos.mpr (L.sv.trans hv))
  have hh := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hl)
  have he : L.density x*L.f x = (x-L.r)*(x-L.s)*L.E.eval x*((x-L.h)*(L.l-x)) := by
    have hp := L.vpos.trans hv
    rw [Frame.density,Frame.f]
    field_simp
  rw [he] at h
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ ht.le) hh.le).trans
    (sub_nonneg.mp h)

theorem shift {x : ℝ} (hx : L.h < x) :
    (L.h-L.r)*(L.h-L.s)*(x-L.τ)^2 ≤ (x-L.r)*(x-L.s)*(L.h-L.τ)^2 := by
  have ht := L.τv.trans (vh L)
  have hp := sub_pos.mpr (ht.trans hx)
  have h {z : ℝ} (hz : L.τ < z) :
      (L.h-z)*(x-L.τ) ≤ (x-z)*(L.h-L.τ) := by
    linarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hz)]
  have hr := h L.τr
  have hs := h (L.τr.trans (L.rc.trans L.cs))
  have hp' := mul_pos (sub_pos.mpr (L.sv.trans (vh L))) hp
  have hr' := mul_pos (sub_pos.mpr (L.rv.trans (vh L))) hp
  linarith only [mul_le_mul hr hs hp'.le (hr'.le.trans hr)]

end
end SPR.N9.Middle66
