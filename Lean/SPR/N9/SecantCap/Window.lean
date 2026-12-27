import SPR.N9.SecantCap.Limit

/-!
# A scale-free exclusion using three prices

q is the ratio of the two low gaps. The same fifth-contact
allowance Q occurs in the second and third estimates.
-/

noncomputable section
namespace SPR.N9.SecantCap
variable {d J t q W Q S A : ℝ}

/-- The low charge is normalized by q, even when q is very small. -/
theorem ratio (hq : 0 < q) (hq' : q ≤ 1) (ht : t < 1)
    (hc : 1 - q + d * (q * rate J) < t) :
    0 < 1 - d * rate J ∧ d * rate J < t ∧ 1 - t < q * (1 - d * rate J) := by
  have hi : 1 - t < q * (1 - d * rate J) := by linarith only [hc]
  have hp := pos_of_mul_pos_right ((sub_pos.mpr ht).trans hi) hq.le
  exact ⟨hp,by linarith only [hi,mul_le_of_le_one_left hp.le hq'],hi⟩

theorem payment (hd : 0 < d) (hj : 0 < J) (ht : 0 < t) (ht' : t < 1)
    (hw : 50 * W ≤ 1) (ha : W * A ≤ d * (3 / 49))
    (he : t * (1 - W) < (1 - t) * (Q + W * A))
    (hq : 0 ≤ Q) (hs : Q * (q * rate J) * J ≤ d * S)
    (hh : 0 < 1 - d * rate J) (hl : d * rate J < t)
    (hu : 1 - t < q * (1 - d * rate J)) :
    demand J < (1 - d * rate J) * S := by
  have hb := positive hj
  have h₁ : d * (49 / 50 * rate J - 3 / 49) < (1 - t) * Q := by
    linarith only [hl,he,mul_le_mul_of_nonneg_left hw ht.le,
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'.le),mul_pos ht hd]
  apply lt_of_mul_lt_mul_left _ hd.le
  unfold demand
  linarith only [mul_lt_mul_of_pos_right h₁ (mul_pos hj hb),
    mul_le_mul_of_nonneg_right hu.le (mul_nonneg hq (mul_pos hj hb).le),
    mul_le_mul_of_nonneg_left hs hh.le]

theorem exclude (hd : 0 < d) (hj : 0 < J) (ht : 0 < t) (ht' : t < 1)
    (hp : 0 < q) (hp' : q ≤ 1) (hc : 1 - q + d * (q * rate J) < t)
    (hu : t < d * (51 / 49))
    (hw : 50 * W ≤ 1) (ha : W * A ≤ d * (3 / 49))
    (he : t * (1 - W) < (1 - t) * (Q + W * A))
    (hq : 0 ≤ Q) (hs : Q * (q * rate J) * J ≤ d * S) (hs' : S ≤ 1)
    (hm : 0 < S → (1 - d) * (J - d) ≤ d ^ 2 * (1 - S)) : False := by
  obtain ⟨h₀,h₁,h₂⟩ := ratio hp hp' ht' hc
  have hr := lt_of_mul_lt_mul_left (h₁.trans hu) hd.le
  exact (outside hd hj hr hs' h₀ hm).not_ge (payment hd hj ht ht' hw ha he hq hs h₀ h₁ h₂).le

end SPR.N9.SecantCap
end
