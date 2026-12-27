import SPR.N9.FreeTail.Physical

/-!
# Eliminating j and l by one terminal comparison and the strict reflection
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

/-- Measured after subtracting v. The constant 5 / 11 comes from the two
actual terminal marks, not from the slope of an extrapolated line. -/
def lastCap := min (C.p - C.v) (C.n - C.v + 5 * (C.q - C.n) / 11)
def lastSpan := C.q - C.n + (C.p - C.n)

theorem valid_cap : C.j - C.v < C.lastCap := by
  apply lt_min (sub_lt_sub_right C.jp _)
  linarith only [C.hn,C.reflected_gap]

theorem lastSpan_pos : 0 < C.lastSpan :=
  add_pos (sub_pos.mpr (C.np.trans C.pq)) (sub_pos.mpr C.np)

theorem valid_span : C.lastSpan < C.l - C.j := by
  have R := C.late_readings
  have hx := R.left
  have hy := hx.trans R.step
  have ht := mul_pos (sub_pos.mpr R.rise) (mul_pos hx hy)
  rw [ArcPair.first hx hy] at ht
  have hh := pos_of_mul_pos_right ht (sub_pos.mpr R.step).le
  have hp := mul_pos (mul_pos (hy.trans R.end_lt) R.first_pos) R.second_pos
  have ha := pos_of_mul_pos_left (hp.trans (sub_pos.mp hh)) (mul_pos hx hy).le
  unfold lastSpan
  linarith only [ha,C.hn,C.γn]

theorem lastCap_pos : 0 < C.lastCap := (sub_pos.mpr C.vj).trans C.valid_cap

def lFee := 1 + C.lastSpan * (C.v - C.z)/
  ((C.lastCap + (C.v - C.z) + C.lastSpan) * C.lastCap)
def pFee := 1 + (C.p - C.v - C.lastCap) * (C.v - C.z) / ((C.p - C.z) * C.lastCap)

theorem fee_l : C.lFee < C.latePremium C.l := by
  rw [C.premium_identity C.jl,lFee]
  apply add_lt_add_right
  have hb := C.lastSpan_pos
  have hc := C.lastCap_pos
  have hv := sub_pos.mpr C.zv
  have hj := sub_pos.mpr C.vj
  have hl := sub_pos.mpr C.jl
  have hz := sub_pos.mpr (C.zv.trans (C.vj.trans C.jl))
  have hs : C.lastSpan * (C.l - C.z) <
      (C.l - C.j) * (C.lastCap + (C.v - C.z) + C.lastSpan) := by
    linarith only [mul_lt_mul_of_pos_right C.valid_span (add_pos hj hv),
      mul_lt_mul_of_pos_left C.valid_cap hl]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_lt_mul hs C.valid_cap.le hj (by positivity)
  linarith only [mul_lt_mul_of_pos_right hm hv]

theorem fee_p : C.pFee < C.latePremium C.p := by
  rw [C.premium_identity C.jp,pFee]
  apply add_lt_add_right
  have hc := C.lastCap_pos
  have hv := sub_pos.mpr C.zv
  have hj := sub_pos.mpr C.vj
  have hz := sub_pos.mpr (C.zv.trans (C.vj.trans C.jp))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right C.valid_cap
    (mul_pos (mul_pos hv hz) (sub_pos.mpr (C.vj.trans C.jp)))]


end SPR.N9.FreePin.Layout
end
