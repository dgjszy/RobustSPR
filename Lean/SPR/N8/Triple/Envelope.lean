import SPR.N8.Triple.Polynomial

/-!
# Two simultaneous consequences of the rate inequality
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

/-- All distances are expressed in units of v. C is the normalized
product of the two excess distances beyond Ω. -/
structure Envelope where
  T : ℝ
  L : ℝ
  Y : ℝ
  z : ℝ
  g : ℝ
  C : ℝ
  ht : 2 ≤ T
  hl : T-1 < L
  hz : 0 < z
  hz' : z ≤ 1
  hg : 0 ≤ g
  hc : 0 ≤ C
  hy : z*L ≤ Y
  lin : Y-z*L ≤ Y*g
  mean : Y ≤ z*L*(1+g/3)^3
  rate : Y*(L-T)+Y*g*L+C*L ≤ L

namespace Envelope

variable (E : Envelope)

theorem lp : 1 < E.L := by linarith only [E.ht,E.hl]
theorem pos : 0 < E.L := zero_lt_one.trans E.lp
theorem yp : 0 < E.Y := (mul_pos E.hz E.pos).trans_le E.hy

theorem large (h : E.T ≤ E.L) : E.Y ≤ E.z * E.T + 1 ∧ E.C ≤ 1 := by
  have hn := mul_le_mul_of_nonneg_right E.hy (sub_nonneg.mpr h)
  have hp := mul_nonneg (mul_nonneg E.yp.le E.hg) E.pos.le
  constructor
  · apply le_of_mul_le_mul_right _ E.pos
    linarith only [hn,E.rate,mul_le_mul_of_nonneg_right E.lin E.pos.le,
      mul_nonneg E.hc E.pos.le]
  · apply le_of_mul_le_mul_right _ E.pos
    linarith only [E.rate,hp,mul_nonneg E.yp.le (sub_nonneg.mpr h)]

theorem product : E.C ≤ 1 + E.z := by
  apply le_of_mul_le_mul_right _ E.pos
  linarith only [E.rate,mul_le_mul_of_nonneg_right E.lin E.pos.le,
    mul_nonneg E.yp.le (sub_nonneg.mpr E.hl.le),
    mul_le_mul_of_nonneg_right E.hy (sub_nonneg.mpr E.lp.le)]

end Envelope

end
end SPR.N8.Triple
