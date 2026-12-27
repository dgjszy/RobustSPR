import SPR.N9.Interval.Both

/-!
# A product bound without splitting the real or nonreal quadratic roots
-/

namespace SPR.N9.Interval

noncomputable section


open SPR.N8.Twin

variable {a b c t d r y : ℝ} {L M : Pair}

/-- One fast quadratic accounts for the factor t. The remaining price is t+r. -/
theorem one_fast (ha : 0 < a) (hab : a < b) (hr : 0 ≤ r)
    (hl : 0 < L.val a) (hm : 0 < M.val a)
    (hf : b * L.val a ≤ a * L.val b) (hg : M.val a ≤ M.val b)
    (he : b * (b + r) * (L.val a * M.val a) ≤ a * (a + r) * (L.val b * M.val b))
    (ht : b ≤ t) (hd : t ≤ d) :
    L.val t * M.val t * (d * (d + r)) ≤ L.val d * M.val d * (t * (t + r)) := by
  have hp := ha.trans hab
  have hh := add_pos_of_pos_of_nonneg ha hr
  have hc := (fast L ha hab hl hf).product (rising M hab hm hg)
  have hk : (b + r) * (L.val a / a * M.val a) ≤ (a + r) * (L.val b / b * M.val b) := by
    field_simp
    linarith only [he]
  have hu := hc.compare hh hk ht hd
  have hx := hp.trans_le ht
  have hz := hx.trans_le hd
  field_simp at hu
  linarith only [hu]

/-- When both factors rise on [a,b], the price is the same as for one
quadratic. There is no loss in the factor from c to d. -/
theorem both (ha : 0 < a) (hab : a < b) (hr : 0 ≤ r)
    (hl : 0 < L.val a) (hm : 0 < M.val a)
    (hf : L.val a ≤ L.val b) (hg : M.val a ≤ M.val b)
    (he : b * (b + r) * (L.val a * M.val a) ≤ a * (a + r) * (L.val b * M.val b))
    (ht : b ≤ t) (hd : t ≤ d) :
    L.val t * M.val t * (d * (d + r)) ≤ L.val d * M.val d * (t * (t + r)) := by
  rcases le_total (b * L.val a) (a * L.val b) with hp|hp
  · exact one_fast ha hab hr hl hm hp hg he ht hd
  rcases le_total (b * M.val a) (a * M.val b) with hq|hq
  · have e := one_fast ha hab hr hm hl hq hf (by linarith only [he]) ht hd
    linarith only [e]
  exact (rising L hab hl hf).slow (rising M hab hm hg) ha hr hp hq he ht hd

/-- One late estimate at c controls the entire window between c and d. -/
theorem late (M : Pair) (hc : 0 < c) (hct : c ≤ t) (htd : t ≤ d) (hdy : d < y)
    (hl : M.val c * (y - d) ^ 2 ≤ M.val d * (y - c) ^ 2) :
    M.val t * (y - d) ^ 2 ≤ M.val d * (y - t) ^ 2 := by
  rcases hct.eq_or_lt with rfl|hx
  · exact hl
  have hp := M.nn (hc.trans_le (hct.trans (htd.trans hdy.le))).le
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr (hx.trans_le htd))
    (sub_pos.mpr ((hx.trans_le htd).trans hdy)))
  have h₁ := mul_le_mul_of_nonneg_left hl (mul_nonneg (sub_nonneg.mpr htd)
    (sub_nonneg.mpr (htd.trans hdy.le)))
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr htd)
    (sub_nonneg.mpr hx.le)) (mul_nonneg (sub_nonneg.mpr hdy.le) hp)
  unfold Pair.val quad at *
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr (hx.trans_le htd).le) h₂]
end
end SPR.N9.Interval

