import SPR.N9.Variance.Bound

/-!
# The common gain on four projected contacts

A single ordered triple of weak roots yields a monic cubic. Its third
divided difference compares all four rows to the same gain. Multiplying
the inequalities by the remaining distance avoids any division by the
gap from a contact to the middle root.
-/

namespace SPR.N9.Variance

variable {a r b c x u s v i p z Y M A B U V : ℝ}

/-- Third divided difference of a monic cubic in the signs of four contacts. -/
theorem cubic_sum (hab : a < b) (hbu : b < u) (huv : u < v) (r c s : ℝ) :
    (r - a) * (s - a) * (c - a) / ((b - a) * (u - a) * (v - a)) +
    (b - r) * (s - b) * (c - b) / ((b - a) * (u - b) * (v - b)) +
    (u - r) * (s - u) * (u - c) / ((u - a) * (u - b) * (v - u)) +
    (v - r) * (v - s) * (v - c) / ((v - a) * (v - b) * (v - u)) = 1 := by
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr hbu
  have h₃ := sub_pos.mpr huv
  have h₄ := sub_pos.mpr (hab.trans hbu)
  have h₅ := sub_pos.mpr (hbu.trans huv)
  have h₆ := sub_pos.mpr ((hab.trans hbu).trans huv)
  field_simp
  ring

private theorem row_le {q d e N : ℝ} (he : 0 ≤ e) (hd : 0 < d)
    (h : Y * q * e ≤ M * N) :
    Y * (q * e ^ 2 / d) ≤ M * (N * e / d) := by
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith only [mul_le_mul_of_nonneg_right h he]

/-- The comparison applies before estimating any of the four weights.
Two non-strict interior inequalities on the centre are sufficient. -/
theorem four_le (hab : a < b) (hbc : b ≤ c) (hcu : c ≤ u) (hbu : b < u) (huv : u < v)
    (ha : Y * A * (c - a) ≤ M * ((r - a) * (s - a)))
    (hb : Y * B * (c - b) ≤ M * ((b - r) * (s - b)))
    (hu : Y * U * (u - c) ≤ M * ((u - r) * (s - u)))
    (hv : Y * V * (v - c) ≤ M * ((v - r) * (v - s))) :
    Y * four a b u v A B U V c ≤ M := by
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr hbu
  have h₃ := sub_pos.mpr huv
  have h₄ := sub_pos.mpr (hab.trans hbu)
  have h₅ := sub_pos.mpr (hbu.trans huv)
  have h₆ := sub_pos.mpr ((hab.trans hbu).trans huv)
  have hA := row_le (sub_nonneg.mpr (hab.le.trans hbc)) (mul_pos (mul_pos h₁ h₄) h₆) ha
  have hB := row_le (sub_nonneg.mpr hbc) (mul_pos (mul_pos h₁ h₂) h₅) hb
  have hU := row_le (sub_nonneg.mpr hcu) (mul_pos (mul_pos h₄ h₂) h₃) hu
  have hV := row_le (sub_nonneg.mpr (hcu.trans huv.le)) (mul_pos (mul_pos h₆ h₅) h₃) hv
  have h := add_le_add (add_le_add (add_le_add hA hB) hU) hV
  rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add,
    cubic_sum hab hbu huv r c s, mul_one] at h
  unfold four
  rwa [sub_sq_comm a c,sub_sq_comm b c]

/-- Common projected price. The four inputs use the very same centre,
ordered nodes, and values of `Y` and `M`. -/
theorem common_price (hY : 0 < Y) (hb : 0 < b) (hbx : b < x)
    (hxu : x < u) (huv : u < v) (hvi : v ≤ i)
    (hp : 1 ≤ p) (hpa : p * x / i * b < a) (hab : a < b)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hbc : b ≤ c) (hcu : c ≤ u)
    (ha : Y * (p * (b - a) * a / (a - p * x / i * b)) * (c - a) ≤ M * ((r - a) * (s - a)))
    (hb' : Y * (b * (i - b) / (x - b) * (1 - z * b / i)) * (c - b) ≤ M * ((b - r) * (s - b)))
    (hu : Y * (u * (i - u) / (u - b) * (1 - z * u / i)) * (u - c) ≤ M * ((u - r) * (s - u)))
    (hv : Y * (p * (v - x)) * (v - c) ≤ M * ((v - r) * (v - s))) :
    Y * (p + (1 - z * x / i) / 2) < M := by
  have low := price_bound hb hbx hxu huv hvi hp hpa hab hz hz' c
  have high := four_le hab hbc hcu (hbx.trans hxu) huv ha hb' hu hv
  exact (mul_lt_mul_of_pos_left low hY).trans_le high

end SPR.N9.Variance

