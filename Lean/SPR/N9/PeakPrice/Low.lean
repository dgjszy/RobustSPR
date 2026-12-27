import SPR.N9.PeakPrice.High

/-!
# Low-product comparisons at the two reverse nodes

The slope test can be shifted by every location below the first
upper even root. For the absolute size we retain both low roots.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Secant

variable (D : Low) {x y b : ℝ}

theorem low_drop (hx : 0 < x) (h : x < y) (hy : y ≤ 1) (hb : b < D.R) :
    D.full y * (1-b*x) < D.full x * (1-b*y) := by
  have ht := hx.trans h
  have hu := h.le.trans hy
  have hr := D.RH.trans D.hi
  have ha := mul_lt_mul_of_pos_left (ratio h (Low.prod hx hu D.hi)
    (Low.prod ht hy D.hi) D.HP) (D.pos ht hy)
  have hd := mul_lt_mul_of_pos_right (D.anti hx h hy)
    (div_pos (sub_pos.mpr (Low.prod hx hu D.pi)) (sub_pos.mpr (Low.prod hx hu D.hi)))
  have hs := mul_pos (sub_pos.mpr (Low.prod ht hy hr))
    (sub_pos.mpr (Low.prod hx hu (hb.trans hr)))
  have he : (1-D.R*y)*(1-b*x) < (1-D.R*x)*(1-b*y) := by
    linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hb)]
  have hp := mul_pos (D.pos hx hu)
    (div_pos (sub_pos.mpr (Low.prod hx hu D.pi)) (sub_pos.mpr (Low.prod hx hu D.hi)))
  have hh := (mul_lt_mul_of_pos_right (ha.trans hd) hs).trans (mul_lt_mul_of_pos_left he hp)
  simpa only [Low.full,Low.B,pair,mul_div_assoc,mul_assoc,mul_left_comm,mul_comm] using hh

theorem single {r s c : ℝ} (hx : 0 < x) (hc : c*x < 1)
    (hs : s*x < 1) (hr : r < c) :
    1 - s*x < pair r s c x := by
  rw [pair,lt_div_iff₀ (sub_pos.mpr hc),mul_comm]
  exact mul_lt_mul_of_pos_right (sub_lt_sub_left (mul_lt_mul_of_pos_right hr hx) _)
    (sub_pos.mpr hs)

theorem low_floor (hx : 0 < x) (hu : x ≤ 1) :
    (1-D.s*x)*(1-D.P*x) < D.full x := by
  have hs := Low.prod hx hu D.si
  have hp := Low.prod hx hu D.pi
  exact mul_lt_mul (single hx (Low.prod hx hu D.ci) hs D.rc)
    (single hx (Low.prod hx hu D.hi) hp D.RH).le (sub_pos.mpr hp) (D.pos hx hu).le

theorem floor_one (hx : 0 < x) (hu : x ≤ 1) (hs : D.s + D.P ≤ 1) :
    1 - x < D.full x := by
  apply lt_trans _ (low_floor D hx hu)
  have hp := D.c0.trans D.cp
  have hr := mul_pos (mul_pos (hp.trans D.ps) hp) (mul_pos hx hx)
  linarith only [mul_le_mul_of_nonneg_right hs hx.le,hr]

end SPR.N9.PeakPrice
end
