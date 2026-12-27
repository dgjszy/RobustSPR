import SPR.N5.Proper.Data

/-!
# Two affine bounds for the last tangency

Use d = x / z and m = 1 / θ. Only the two endpoints of the m interval
are needed. The proof includes the cases p = d and c = x.
-/

namespace SPR.N5.Proper.Last

noncomputable section

/-- Difference of the leading and constant weights, after rescaling. -/
def diff (p d x c m : ℝ) : ℝ :=
  (p - d) / (1 - d) * ((p * (1 - d) + x - c) * m -
    (x - c * d) * (1 + 1 / p - (p - d) / p / (x - d)))

variable {p d x c m : ℝ}

/-- A single constraint expresses the order of the two even edges. -/
theorem fraction (hp : 0 < p) (hd : 0 < d) (h1 : d < 1) (hx : 1 < x)
    (ord : p * (1 - d) ≤ (1 - p) * x) :
    (p - d) / p * (x / (x - d)) ≤ 1 - d := by
  have hxd := sub_pos.mpr (h1.trans hx)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ord hd.le]

theorem slope (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (dp : d ≤ p) (hx : 1 < x) (ord : p * (1 - d) ≤ (1 - p) * x) :
    0 ≤ x - 1 + 2 * (1 - p) -
      (p - d) / (1 - d) * (2 - d * (1 + 1 / p - (p - d) / p / (x - d))) := by
  have hg := sub_pos.mpr (dp.trans_lt hp1)
  have hxd := sub_pos.mpr ((dp.trans_lt hp1).trans hx)
  have hh : 2 - d * (1 + 1 / p - (p - d) / p / (x - d)) =
      1 - d + (p - d) / p * (x / (x - d)) := by
    field_simp
    ring
  rw [hh]
  have h₁ := fraction hp hd (dp.trans_lt hp1) hx ord
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add_right h₁ (1 - d))
    (div_nonneg (sub_nonneg.mpr dp) hg.le)
  have h₃ : 0 ≤ x + 1 - 4 * p + 2 * d := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < x + (1 - d) by linarith)
    nlinarith only [ord, sq_nonneg (x - 1),
      mul_nonneg hd.le (show 0 ≤ x + 1 - 2 * d by linarith)]
  have h₄ := div_mul_cancel₀ (p - d) hg.ne'
  linarith only [h₂, h₃, h₄]

private theorem base (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (dp : d ≤ p) (hx : 1 < x) (ord : p * (1 - d) ≤ (1 - p) * x) :
    0 ≤ (1 - p) * ((1 - p) * 2 + x - 1) + diff p d x 1 2 := by
  have hg := sub_pos.mpr (dp.trans_lt hp1)
  have hxd := sub_pos.mpr ((dp.trans_lt hp1).trans hx)
  have eq : (1 - p) * ((1 - p) * 2 + x - 1) + diff p d x 1 2 =
      d * (1 - p)^2 * x / (p * (1 - d)) + (1 - 2 * p) * (1 - 2 * p + d) := by
    unfold diff
    field_simp
    ring
  rw [eq]
  have h : d * (1 - p) ≤ d * (1 - p)^2 * x / (p * (1 - d)) := by
    rw [le_div_iff₀ (mul_pos hp hg)]
    have hw := sub_pos.mpr hp1
    linear_combination d * (1 - p) * ord
  rcases le_total 0 (2 - 3 * p) with h₁ | h₁
  · linarith only [h, sq_nonneg (1 - 2 * p), mul_nonneg hd.le h₁]
  · linarith only [h, sq_nonneg (1 - p), mul_le_mul_of_nonpos_right dp h₁]

private theorem mono (dp : d ≤ p) (hp1 : p < 1) (cx : c ≤ x)
    (hp : 0 < p) {m' : ℝ} (hm : m ≤ m') : diff p d x c m ≤ diff p d x c m' := by
  have hg := sub_pos.mpr (dp.trans_lt hp1)
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) ?_
  · exact mul_le_mul_of_nonneg_left hm (by linarith only [cx, mul_pos hp hg])
  · exact div_nonneg (sub_nonneg.mpr dp) hg.le

/-- The lower estimate is attained at the smaller interpolation endpoint. -/
theorem lower (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (dp : d ≤ p) (hc : 1 < c) (cx : c ≤ x) (ord : p * (1 - d) ≤ (1 - p) * x)
    (hm : 2 ≤ m) : 0 ≤ (c - p) * ((1 - p) * m + x - 1) + diff p d x c m := by
  have h₁ := base hp hp1 hd dp (hc.trans_le cx) ord
  have h₂ := slope hp hp1 hd dp (hc.trans_le cx) ord
  have h₃ := mono dp hp1 cx hp hm
  have h₄ := mul_nonneg (sub_nonneg.mpr hc.le) h₂
  have h₅ := mul_nonneg (sub_nonneg.mpr (hp1.trans hc).le)
    (mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hm))
  unfold diff at h₁ h₃ ⊢
  linarith only [h₁, h₃, h₄, h₅]

/-- The last allowed weight is bounded by the top odd constant. -/
private theorem cap (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (dp : d ≤ p) (hc : 1 < c) (cx : c ≤ x) (ord : p * (1 - d) ≤ (1 - p) * x) :
    diff p d x c (c + x / (x - d)) ≤ (p - d) / (1 - d) * (d + (c - 1) * (x - 1)) := by
  have hg := sub_pos.mpr (dp.trans_lt hp1)
  have hxd := sub_pos.mpr ((dp.trans_lt hp1).trans (hc.trans_le cx))
  have hw := sub_pos.mpr hp1
  have hu := sub_pos.mpr hc
  have hpd := sub_nonneg.mpr dp
  have hq := div_nonneg hpd hp.le
  have hβ := div_pos hd hxd
  have hτ := div_pos (zero_lt_one.trans (hc.trans_le cx)) hxd
  have eq : diff p d x c (c + x / (x - d)) =
      (p - d) / (1 - d) * (1 - 2 * (1 - p) * (1 - d) - (1 - p) * x / p -
        (1 - d) * (1 - p) * (d / (x - d)) +
        (c - 1) * (x - 1 - (1 - p) * (1 - d) - (p - d) / p * (x / (x - d)) - d / (x - d)) -
        (c - 1)^2) := by
    unfold diff
    field_simp
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hpd hg.le)
  have h₁ : 1 - d ≤ (1 - p) * x / p := by
    rw [le_div_iff₀ hp]
    linarith only [ord]
  linarith only [h₁, mul_pos hw hg, mul_pos (mul_pos hg hw) hβ,
    mul_pos hu (mul_pos hw hg), mul_nonneg hu.le (mul_nonneg hq hτ.le),
    mul_pos hu hβ, sq_nonneg (c - 1)]

private theorem tail (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (dp : d ≤ p) (hx : 1 < x) (ord : p * (1 - d) ≤ (1 - p) * x) :
    (p - d) / p * ((p - d) / (1 - d) * d) ≤ (1 - p) * (x - 1 + (1 - p)) := by
  have hg := sub_pos.mpr (dp.trans_lt hp1)
  have hxd := sub_pos.mpr ((dp.trans_lt hp1).trans hx)
  have hw := sub_pos.mpr hp1
  have hpd := sub_nonneg.mpr dp
  have hq := div_nonneg hpd hp.le
  have hr : (p - d) / (1 - d) ≤ p := by
    rw [div_le_iff₀ hg]
    linarith only [mul_pos hd hw]
  have h₁ := fraction hp hd (dp.trans_lt hp1) hx ord
  rw [← mul_div_assoc, div_le_iff₀ hxd] at h₁
  have h₂ : (p - d) / p * p ≤ (1 - p) * (x - d) := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans hx)
    linarith only [mul_le_mul_of_nonneg_left h₁ hp.le, mul_le_mul_of_nonneg_right ord hxd.le]
  have h₃ : d * (x - d) ≤ x - 1 + (1 - p) := by
    apply le_of_mul_le_mul_left _ (show 0 < x + (1 - d) by linarith)
    linarith only [ord, mul_nonneg hg.le (sq_nonneg (x - d))]
  calc
    _ ≤ (p - d) / p * (p * d) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hr hd.le) hq
    _ = (p - d) / p * p * d := (mul_assoc _ _ _).symm
    _ ≤ (1 - p) * (x - d) * d := mul_le_mul_of_nonneg_right h₂ hd.le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h₃ hw.le]

/-- The opposite inequality needs only a fraction of the difference. -/
theorem upper (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (dp : d ≤ p) (hc : 1 < c) (cx : c ≤ x) (ord : p * (1 - d) ≤ (1 - p) * x)
    (hm : m ≤ c + x / (x - d)) (hm' : 2 ≤ m) :
    (p - d) / p * diff p d x c m ≤ (c - p) * ((1 - p) * m + x - 1) := by
  have hg := sub_pos.mpr (dp.trans_lt hp1)
  have hpd := sub_nonneg.mpr dp
  have hq := div_nonneg hpd hp.le
  have h₁ := (mono dp hp1 cx hp hm).trans (cap hp hp1 hd dp hc cx ord)
  have h₂ := tail hp hp1 hd dp (hc.trans_le cx) ord
  have h₃ : (p - d) / p * ((p - d) / (1 - d)) ≤ 1 := by
    exact mul_le_one₀ ((div_le_one hp).mpr (by linarith))
      (div_nonneg hpd hg.le) ((div_le_one hg).mpr (by linarith))
  have h₄ := mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr (hc.trans_le cx).le))
  have hw := sub_pos.mpr hp1
  have h₅ := mul_le_mul_of_nonneg_left hm' (mul_nonneg (sub_nonneg.mpr (hp1.trans hc).le) hw.le)
  linarith only [mul_le_mul_of_nonneg_left h₁ hq, h₂, h₄, h₅,
    sq_nonneg (1 - p), mul_pos (sub_pos.mpr hc) hw]

end
end SPR.N5.Proper.Last
