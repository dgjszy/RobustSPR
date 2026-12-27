import SPR.N9.SingleWindow.Outer

/-!
# One unit of length throughout the three comparisons
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout

def amount (t : Layout) (z : ℝ) :=
  (z - t.r) * (z - t.s) / (z - t.c) * ((t.i - z) / t.i) * ((t.h - z) / t.h) * (t.d / (t.d - z))

def refund (t : Layout) (z : ℝ) :=
  1 / z * ((t.β - 1) / (t.β - z)) * ((t.ν - 1) / (t.ν - z))

end SPR.N9.SingleScale.Layout

namespace SPR.N9.SingleWindow
open SingleScale Twelve SPR.N8
variable (C : Pole44.Chart) (hs : C.row = 6) (L : Twin.Pair)

private theorem combine {w : ℝ} (hw : 0 < w) (x y z : ℝ) :
    x / w * (y / w) / (z / w) = x * y / z / w := by
  rw [← mul_div_assoc,div_div_div_cancel_right₀ hw.ne']
  simp only [div_eq_mul_inv]
  ac_rfl

theorem amount_eq (y : ℝ) :
    (readout C).amount (rel C y) = rate (C.capture hs L) y / (C.w - C.τ) := by
  change (rel C y - rel C C.r) * (rel C y - rel C C.s) / (rel C y - rel C C.c)*
    ((rel C C.i - rel C y) / rel C C.i) * ((rel C C.h - rel C y) / rel C C.h)*
    (rel C C.d / (rel C C.d - rel C y)) = _
  have hp := sub_pos.mpr C.τw
  simp only [diff]
  simp only [rel,div_div_div_cancel_right₀ hp.ne',combine hp]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  rfl

theorem refund_lt {y : ℝ} (hy : C.w < y) (hi : y < C.i) :
    (readout C).refund (rel C y) < pot (C.capture hs L) C.w / pot (C.capture hs L) y := by
  have hw := sub_pos.mpr C.τw
  have hh := C.τp.trans C.τw
  have hb := hi.trans (C.iu.trans (C.uv.trans (C.vd.trans (C.dx.trans C.xβ))))
  have hn := hb.trans (C.βh.trans C.hν)
  have he : 1 / rel C y < C.w / y := by
    rw [rel,one_div_div,div_lt_div_iff₀ (sub_pos.mpr (C.τw.trans hy)) (hh.trans hy)]
    linarith only [mul_pos C.τp (sub_pos.mpr hy)]
  have hu : (readout C).refund (rel C y) =
      1 / rel C y * ((C.β - C.w) / (C.β - y)) * ((C.ν - C.w) / (C.ν - y)) := by
    change 1 / rel C y * ((rel C C.β - 1) / (rel C C.β - rel C y))*
      ((rel C C.ν - 1) / (rel C C.ν - rel C y)) = _
    rw [← fourth C]
    simp only [diff,div_div_div_cancel_right₀ hw.ne']
  rw [hu]
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
    (div_pos (sub_pos.mpr C.wβ) (sub_pos.mpr hb)))
    (div_pos (sub_pos.mpr C.wν) (sub_pos.mpr hn))) ?_
  change _ = C.w * (C.β - C.w) * (C.ν - C.w) / (y * (C.β - y) * (C.ν - y))
  rw [div_mul_div_comm,div_mul_div_comm]

end SPR.N9.SingleWindow
end
