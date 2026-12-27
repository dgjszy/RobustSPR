import SPR.N9.PeakChart.Endpoint

/-!
# A capped secant with the residue of the low pole retained

The low polynomial pair is in any common chart. Only three values
of the positive high function are needed, with a strict chord inequality.
-/

noncomputable section
namespace SPR.N9.PeakArc
open PeakChart

variable {r c s e v f z : ℝ}

def rate (r c s v f : ℝ) := 1 + (c - r) * (s - c) / ((v - c) * (f - c))

theorem rate_gt (hr : r < c) (hs : c < s) (hv : c < v) (hf : c < f) :
    1 < rate r c s v f :=
  lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs))
    (mul_pos (sub_pos.mpr hv) (sub_pos.mpr hf)))

theorem difference (hc : c < v) (he : e < v) (hf : v < f) (r s : ℝ) :
    low r c s e f * (f - e) - low r c s e v * (v - e) =
      (f - v) * rate r c s v f := by
  rw [low,low,← div_div,div_mul_cancel₀ _ (sub_pos.mpr (he.trans hf)).ne',
    ← div_div,div_mul_cancel₀ _ (sub_pos.mpr he).ne',rate]
  have h₁ := sub_pos.mpr hc
  have h₂ := sub_pos.mpr (hc.trans hf)
  field_simp
  ring

variable {A B C q : ℝ}

theorem charge (hr : r < c) (hs : c < s) (hv : s < v) (he : e < v) (hf : v < f)
    (ha : 0 < A) (hq : q * A ≤ C)
    (hh : (f - e) * B - (v - e) * C ≤ (f - v) * A)
    (hp : low r c s e f * C < low r c s e v * B) :
    q * rate r c s v f < low r c s e v := by
  have hc := hs.trans hv
  have hg : 0 < low r c s e v :=
    div_pos (mul_pos (sub_pos.mpr (hr.trans hc)) (sub_pos.mpr hv))
      (mul_pos (sub_pos.mpr hc) (sub_pos.mpr he))
  have ht := sub_pos.mpr hf
  have hi := zero_lt_one.trans (rate_gt hr hs hc (hc.trans hf))
  apply lt_of_mul_lt_mul_right _ (mul_pos ht ha).le
  linarith only [mul_lt_mul_of_pos_left hp (sub_pos.mpr (he.trans hf)),
    mul_le_mul_of_nonneg_left hh hg.le,mul_le_mul_of_nonneg_left hq (mul_pos ht hi).le,
    congrArg (fun x : ℝ => x * C) (difference hc he hf r s)]

theorem transfer (hr : r < c) (hs : c < s) (hv : s < v) (he : e < v)
    (hz : v < z) (hf : z < f) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hp : q * rate r c s v f < low r c s e v) :
    q * rate r c s z f < low r c s e z := by
  have hc := hs.trans hv
  have h₁ := sub_pos.mpr hc
  have h₂ := sub_pos.mpr (hc.trans hz)
  have h₃ := sub_pos.mpr ((hc.trans hz).trans hf)
  have h₄ := mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs)
  have ha : rate r c s z f ≤ rate r c s v f :=
    add_le_add_right (div_le_div_of_nonneg_left h₄.le (mul_pos h₁ h₃)
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hz.le _) h₃.le)) _
  have hb : rate r c s z f ≤ rate r c s v z :=
    add_le_add_right (div_le_div_of_nonneg_left h₄.le (mul_pos h₁ h₂)
      (mul_le_mul (sub_le_sub_right hz.le _) (sub_le_sub_right hf.le _) h₂.le h₂.le)) _
  have a := (mul_le_mul_of_nonneg_left ha hq).trans_lt hp
  have b := (mul_le_of_le_one_left (zero_lt_one.trans (rate_gt hr hs (hc.trans hz)
    ((hc.trans hz).trans hf))).le hu).trans hb
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (he.trans hz)).le
  linarith only [difference hc he hz r s, mul_lt_mul_of_pos_right a (sub_pos.mpr he),
    mul_le_mul_of_nonneg_right b (sub_pos.mpr hz).le]

end SPR.N9.PeakArc
end
