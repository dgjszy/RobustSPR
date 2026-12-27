import SPR.N9.Beam.Pay

/-!
# Three denominator comparisons and the two low squared factors
-/

namespace SPR.N9.Beam

noncomputable section


variable {z e O j r w y t k : ℝ}

theorem lower_roof (hz : 0 < z) (he : 0 < e) (ho : 0 < O) (hr : e < r)
    (hj : r < j) (hy : j < y) (hw : y < w) (ht : 0 ≤ t) :
    line z (-O) * line z e * line z j * line z r *
        line z (t + 2 * w + 2 * y - e - j - r + O) ≤
      line z t * (line z w * line z y) ^ 2 := by
  have h₁ := line_pos hz he.le
  have h₂ := line_pos hz (he.trans hr).le
  have h₃ := line_pos hz (he.trans (hr.trans hj)).le
  have h₄ := line_pos hz (he.trans (hr.trans (hj.trans hy))).le
  have h₅ := line_pos hz (he.trans (hr.trans (hj.trans (hy.trans hw)))).le
  have h₆ := line_pos hz ht
  have h₀ : 1 * line z w ≤ line z w := (one_mul _).le
  have ha := higher h₀ zero_le_one (hy.trans hw).le hy.le h₄.le
  have hb := higher ha (mul_pos one_pos h₃).le
    (by linarith only [hw,hy,hj] : r ≤ w + y - j) (hj.trans hy).le h₄.le
  have hc := higher hb (mul_pos (mul_pos one_pos h₃) h₂).le
    (by linarith only [hw,hy,hj,hr] : e ≤ w + y - j + y - r)
    (hr.trans (hj.trans (hy.trans hw))).le h₅.le
  have hd := higher hc (mul_pos (mul_pos (mul_pos one_pos h₃) h₂) h₁).le
    (by linarith only [hw,hy,hj,hr,he,ho] : -O ≤ w + y - j + y - r + w - e)
    (neg_nonpos.mpr ho.le |>.trans ht) h₆.le
  rw [show w + y - j + y - r + w - e + t - -O =
    t + 2 * w + 2 * y - e - j - r + O by ring,one_mul] at hd
  rw [sq]
  convert hd using 1 <;> ac_rfl

theorem strict_roof (hz : 0 < z) (he : 0 < e) (ho : 0 < O) (ho' : 0 < line z (-O))
    (hr : e < r) (hj : r < j) (hy : j < y) (hw : y < w) (ht : 0 ≤ t)
    (hk : 1 ≤ k) (hk' : 0 < 1 - k * z) (ha : t + 2 * w + 2 * y - e - j - r + O ≤ 1) :
    line z (-O) * line z e * line z j * line z r *
      line z (t + 2 * (-1 + -k + w + y) - (-O + e + j + r)) <
        line z t * ((1 - z) * (1 - k * z) * line z w * line z y) ^ 2 := by
  have hp := mul_pos (mul_pos (mul_pos ho' (line_pos hz he.le))
    (line_pos hz (he.trans (hr.trans hj)).le)) (line_pos hz (he.trans hr).le)
  have hb : 0 < t + 2 * w + 2 * y - e - j - r + O := by linarith only [ht,he,ho,hr,hj,hy,hw]
  have h₁ := mul_lt_mul_of_pos_left (head_cost hz hk hk' hb ha) hp
  rw [show t + 2 * (-1 + -k + w + y) - (-O + e + j + r) =
      t + 2 * w + 2 * y - e - j - r + O - 2 * (1 + k) by ring]
  refine h₁.trans_le ?_
  have hl := lower_roof hz he ho hr hj hy hw ht
  convert mul_le_mul_of_nonneg_left hl (sq_nonneg ((1 - z) * (1 - k * z))) using 1 <;> ring

end
end SPR.N9.Beam

