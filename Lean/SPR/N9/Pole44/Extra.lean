import SPR.N8.TailPeak.Chord

/-!
# Paying for the extra root in the final chord
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.TailPeak

/-- The increase between zero and η pays for the pole displacement. -/
theorem displacement {c x y z e : ℝ} (hc : c < 0) (he : 0 < e)
    (hx : e < x) (hy : x < y) (hz : y < z)
    (h : (-c) * x * y * z ≤ (e - c) * (x - e) * (y - e) * (z - e)) : -c < x - e := by
  have hp := he.trans hx
  have hq := hp.trans hy
  have hr := hq.trans hz
  have hu : (y-e)*(z-e) < y*z := mul_lt_mul
    (sub_lt_self _ he) (sub_lt_self _ he).le (sub_pos.mpr (hx.trans (hy.trans hz))) hq.le
  have hw := h.trans_lt (show (e-c)*(x-e)*(y-e)*(z-e) < (e-c)*(x-e)*(y*z) by
    rw [mul_assoc _ (y-e)]
    exact mul_lt_mul_of_pos_left hu (mul_pos (sub_pos.mpr (hc.trans he)) (sub_pos.mpr hx)))
  rw [mul_assoc _ y] at hw
  have hh := lt_of_mul_lt_mul_right hw (mul_pos hq hr).le
  apply lt_of_mul_lt_mul_left _ he.le
  linarith only [hh]

/-- A left shift loses less than a larger motion farther right. -/
theorem extra {c r x m p : ℝ} (hc : c < 0) (hr : 0 < r) (hd : -c < x - r)
    (hx : x < m) (hm : m < p) :
    p/m * Chord.dist m p r < Chord.dist m p c * Chord.dist m p x := by
  have hxr : r < x := by linarith only [hc,hd]
  have hu := hxr.trans hx
  have hp := hr.trans hu
  have hq := hc.trans hp
  have hy := mul_pos (sub_pos.mpr hm) (sub_pos.mpr hxr)
  have hv := mul_lt_mul (sub_lt_self m (hr.trans hxr))
    (sub_lt_sub_left (hc.trans hr) p).le (sub_pos.mpr (hu.trans hm)) hp.le
  have hh : (p-m)*(-c)*((m-x)*(p-r)) < (p-m)*(x-r)*(m*(p-c)) :=
    mul_lt_mul (mul_lt_mul_of_pos_left hd (sub_pos.mpr hm)) hv.le
      (mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hu.trans hm))) hy.le
  simp only [Chord.dist,abs_of_pos (sub_pos.mpr hu),abs_of_pos (sub_pos.mpr (hu.trans hm)),
    abs_of_pos (sub_pos.mpr hq),abs_of_pos (sub_pos.mpr (hq.trans hm)),
    abs_of_pos (sub_pos.mpr hx),abs_of_pos (sub_pos.mpr (hx.trans hm))]
  rw [div_mul_div_comm,div_mul_div_comm,div_lt_div_iff₀ (mul_pos hp (sub_pos.mpr hu))
    (mul_pos (sub_pos.mpr hq) (sub_pos.mpr hx))]
  linarith only [hh]
end
end SPR.N9.Pole44
