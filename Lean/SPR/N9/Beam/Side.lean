import SPR.N9.Beam.DriftWidth
import SPR.N9.Beam.Pay

/-!
# Paying for each physical width with the same loss at the low root
-/

namespace SPR.N9.Beam

noncomputable section


variable {z e O h d l j r k V a : ℝ}

theorem Paid.drop (p : Paid e z V a) (hz : 0 < z) (hk : 4 * e ≤ k) :
    (1 - k * z) * V ≤ Beam.line z (a - k) := by
  unfold Beam.line
  linarith only [p.line,mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) hz.le)
    (sub_nonneg.mpr p.one)]

theorem even_upper (p : Paid e z V a) (hz : 0 < z) (he : 0 < e)
    (ho : 0 < line z (-O)) (hr : e < r) (hl : r < l) (hj : l < j) (hh : j < h)
    (hb : 4 * h ≤ k) :
    line z e * (line z (-O) * (1 - k * z) * line z h * line z l) * V ≤
      line z (-O) * line z e * line z j * line z r *
        line z (e + (-O + -k + h + l) + a - (-O + e + j + r)) := by
  have hp := he.trans (hr.trans (hl.trans hj))
  have hg : (1 - k * z) * V ≤ 1 * line z (a - k) := by
    rw [one_mul]
    exact p.drop (k := k) hz (by linarith only [hb,hr,hl,hj,hh])
  have hv := under hg zero_le_one (by linarith only [p.hi,hb,hp,hr,hl,hj,hh] : a - k ≤ j)
    hh.le (line_pos hz (hp.trans hh).le).le
  have hw := under hv (mul_pos one_pos (line_pos hz hp.le)).le
    (by linarith only [p.hi,hb,he,hr,hl,hj,hh] : a - k + h - j ≤ r) hl.le
    (line_pos hz (he.trans (hr.trans hl)).le).le
  rw [show e + (-O + -k + h + l) + a - (-O + e + j + r) = a - k + h - j + l - r by ring]
  rw [one_mul] at hw
  convert mul_le_mul_of_nonneg_left hw (mul_pos ho (line_pos hz he.le)).le using 1 <;> ac_rfl

theorem odd_upper (p : Paid e z V a) (hz : 0 < z) (he : 0 < e)
    (ho : 0 < line z (-O)) (hop : 0 < O) (hr : e < r) (hj : r < j)
    (hd : e < d) (hb : 4 * e ≤ k - O) :
    ((1 - k * z) * line z d * line z j * line z r) * V ≤
      line z (-O) * line z e * line z j * line z r *
        line z (-k + d + j + r + a - (-O + e + j + r)) := by
  have hk : (1 - k * z) ≤ line z (-O) * (1 - (k - O) * z) := by
    unfold line
    have hc : 0 ≤ k - O := by linarith only [hb,he]
    linarith only [mul_nonneg (mul_nonneg hop.le hc) (sq_nonneg z)]
  have hv := (mul_le_mul_of_nonneg_right hk (zero_le_one.trans p.one)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (p.drop hz hb) ho.le :
      _ ≤ line z (-O) * line z (a - (k - O)))
  have hw := under hv ho.le (by linarith only [p.hi,he,hb] : a - (k - O) ≤ e)
    hd.le (line_pos hz (he.trans hd).le).le
  rw [show -k + d + j + r + a - (-O + e + j + r) = a - (k - O) + d - e by ring]
  have ht := mul_pos (line_pos hz (he.trans (hr.trans hj)).le)
    (line_pos hz (he.trans hr).le)
  convert mul_le_mul_of_nonneg_right hw ht.le using 1 <;> ac_rfl

end
end SPR.N9.Beam

