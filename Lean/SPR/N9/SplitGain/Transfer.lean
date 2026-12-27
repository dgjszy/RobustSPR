import SPR.N9.SplitGain.Move

/-!
# The same chord transports from the two marks to the two higher roots
-/

namespace SPR.N9.SplitGain

noncomputable section

open Ratio

variable {r c s v d x y a b : ℝ}

theorem change (hr : 0 ≤ r) (hc : r < c) (hs : c < s) (hv : s < v)
    (hd : v < d) (hx : d < x) : 0 < tilt c r s v d x ∧
    Real.log (tilt c r s v d x) = Real.log (x - d) - Real.log (x - v) +
      (Real.log x + Real.log (x - c) - (Real.log (x - r) + Real.log (x - s))) := by
  have hsx := hv.trans (hd.trans hx)
  have hcx := hs.trans hsx
  have hrx := hc.trans hcx
  have hp := hr.trans_lt hrx
  have hd' := sub_pos.mpr hx
  have hv' := sub_pos.mpr (hd.trans hx)
  have ha := sub_pos.mpr hcx
  have hb := sub_pos.mpr hrx
  have he := sub_pos.mpr hsx
  have hm := mul_pos hp ha
  have hn := mul_pos hb he
  refine ⟨mul_pos (div_pos hd' hv') (div_pos hm hn),?_⟩
  rw [tilt,fraction,Real.log_mul (div_pos hd' hv').ne' (div_pos hm hn).ne',
    Real.log_div hd'.ne' hv'.ne',Real.log_div hm.ne' hn.ne',
    Real.log_mul hp.ne' ha.ne',Real.log_mul hb.ne' he.ne']

theorem transfer (hr : 0 ≤ r) (hc : r < c) (hs : c < s) (hv : s < v)
    (hd : v < d) (hx : d < x) (ha : x < a) (hy : a < y) (hb : y < b)
    (hh : step x y 0 + step x y c + step x y d < step x y r + step x y s + step x y v) :
    tilt c r s v d b < tilt c r s v d a := by
  have xy := ha.trans hy
  have dy := hx.trans xy
  have ab := hy.trans hb
  have va := hd.trans (hx.trans ha)
  have vb := va.trans ab
  obtain ⟨px,ex⟩ := change hr hc hs hv hd hx
  obtain ⟨py,ey⟩ := change hr hc hs hv hd dy
  have he : 0 < tilt c r s v d x - tilt c r s v d y := by
    apply sub_pos.mpr
    rw [← Real.log_lt_log_iff py px,ex,ey]
    simp only [step,changeLog,sub_zero] at hh
    linarith only [hh]
  have k := hc.trans hs
  have p := sub_pos.mpr (hd.trans hx)
  have q := sub_pos.mpr (hd.trans dy)
  rw [price k hv (hd.trans hx) (hd.trans dy)] at he
  have hj := pos_of_mul_pos_right he (div_pos (sub_pos.mpr xy) (mul_pos p q)).le
  have ht := hr.trans_lt k
  have h₁ := div_nonneg (mul_nonneg hr (sub_pos.mpr hc).le) (sub_pos.mpr k).le
  have h₂ := div_pos (mul_pos ht (sub_pos.mpr hs)) (sub_pos.mpr k)
  apply sub_pos.mp
  rw [price k hv va vb]
  apply mul_pos (div_pos (sub_pos.mpr ab) (mul_pos (sub_pos.mpr va) (sub_pos.mpr vb)))
  exact hj.trans (sub_lt_sub_right (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (increasing (k.trans hv) hd hx ha dy hb).le h₁)
    (mul_lt_mul_of_pos_left (increasing hv hd hx ha dy hb) h₂)) _)
end
end SPR.N9.SplitGain

