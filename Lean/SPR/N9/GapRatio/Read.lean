import SPR.N9.GapRatio.Increase

/-!
# Cancelling the true leading coefficients before comparing the two contacts
-/
namespace SPR.N9.GapRatio
noncomputable section

theorem scale {A B E F t r s h l c d j α i Y O ξ K N : ℝ}
    (ha : 0 < A) (hf : 0 < F) (ht : 0 < t)
    (hc : c < t) (hξ : ξ < t) (hd : t < d) (hj : t < j) (hn : t < N)
    (he : B * ((t - c) * (t - d) * (t - j)) * (E * (t * (t - ξ) * (t - K) * (t - N))) +
      A * ((t - r) * (t - s) * (t - h) * (t - l)) *
        (F * ((t - α) * (t - i) * (t - Y) * (t - O))) = 0) :
    core s c ξ h Y d t * extra r α l j O N t * (t - i) = B * E / (A * F) * (t - K) := by
  have h₁ := sub_pos.mpr hc
  have h₂ := sub_pos.mpr hξ
  have h₃ := sub_pos.mpr hd
  have h₄ := sub_pos.mpr hj
  have h₅ := sub_pos.mpr hn
  rw [← neg_sub d t, ← neg_sub j t, ← neg_sub N t, ← neg_sub h t,
    ← neg_sub l t, ← neg_sub Y t, ← neg_sub O t] at he
  simp only [mul_neg, neg_mul, neg_neg] at he
  unfold core head tail extra
  field_simp
  rw [neg_add_eq_sub, sub_eq_zero] at he
  convert he using 1 <;> ac_rfl

end
end SPR.N9.GapRatio
