import SPR.N9.PoleHeight.Charts

/-!
# Transport of a positive logarithmic derivative through a monic quadratic

A contact gives a lower bound at w. The conclusion uses the value at
c < w, where the width term vanishes. A real double root is allowed.
-/
namespace SPR.N9.FourthRadius
noncomputable section

private theorem scalar {t k U J R : ℝ} (ht : 0 < t) (hU : 0 < U)
    (hR : 0 ≤ R) (hu : k * t < 1) (hj : k * U < J)
    (hs : J ^ 2 ≤ 4 * U) (hr : R ^ 2 ≤ U - t * J + t ^ 2) :
    k * (R + t) < 2 := by
  rcases le_or_gt k 0 with hk|hk
  · exact (mul_nonpos_of_nonpos_of_nonneg hk (add_nonneg hR ht.le)).trans_lt
      (by norm_num)
  have h₁ : k ^ 2 * U < 4 := by
    apply lt_of_mul_lt_mul_right _ hU.le
    rw [mul_assoc, ← sq, ← mul_pow]
    exact (pow_lt_pow_left₀ hj (mul_pos hk hU).le (by decide : 2 ≠ 0)).trans_le hs
  have h₂ : R ^ 2 < U * (1 - k * t) + t ^ 2 := by
    linarith only [hr, mul_lt_mul_of_pos_left hj ht]
  have h₃ : (k * R) ^ 2 < (2 - k * t) ^ 2 := by
    linarith only [mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos hk),
      mul_lt_mul_of_pos_right h₁ (sub_pos.mpr hu)]
  have h₄ : k * R < 2 - k * t :=
    lt_of_not_ge fun hn => (not_lt_of_ge
      (pow_le_pow_left₀ (by linarith only [hu]) hn 2)) h₃
  linarith only [h₄]

/-- The same conclusion works with any lower bound for the radius at c. -/
theorem transported {w c B R : ℝ} {L : SPR.N8.Twin.Pair}
    (hc : c < w) (hb : 0 < B) (hp : 0 < L.val w) (hR : 0 ≤ R)
    (hr : R ^ 2 ≤ L.val c) (hs : (w - L.m) ^ 2 ≤ L.val w)
    (h : 1 / (w - c) - B < 2 * (w - L.m) / L.val w) :
    1 < (w - c) * (B + 2 / (R + (w - c))) := by
  have ht := sub_pos.mpr hc
  have hu : (1 / (w - c) - B) * (w - c) < 1 := by
    rw [sub_mul, div_mul_cancel₀ _ ht.ne']
    exact sub_lt_self _ (mul_pos hb ht)
  have he : L.val c = L.val w - (w - c) * (2 * (w - L.m)) + (w - c) ^ 2 := by
    unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
    ring
  have hj := scalar ht hp hR hu ((lt_div_iff₀ hp).mp h)
    (by linarith only [hs]) (hr.trans_eq he)
  have hlow := (lt_div_iff₀ (add_pos_of_nonneg_of_pos hR ht)).mpr hj
  rw [← div_lt_iff₀' ht]
  linarith only [hlow]

end
end SPR.N9.FourthRadius
