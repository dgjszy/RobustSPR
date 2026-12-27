import SPR.N9.Quartet.Endpoint

/-!
# Positivity throughout the transition between the two sizes
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


private theorem minimum {m k : ℝ} (hm : 4 / 5 ≤ m) :
    (2 - k) * (m + k) < 4 * m * (k ^ 2 + m) := by
  have hh : 0 < 4 * (4 * m + 1) * (4 * m ^ 2 - 2 * m) - (m - 2) ^ 2 := by
    obtain ⟨x,hx,h⟩ := exists_nonneg_add_of_le hm
    rw [←h]
    ring_nf
    positivity
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * (4 * m + 1) by linarith only [hm])
  linarith only [hh,sq_nonneg (2 * (4 * m + 1) * k + m - 2)]

theorem low_end (hm : M.m ≤ 4 / 5) : 0 < M.D := by
  apply lt_of_lt_of_le _ M.base
  unfold L₀
  have hp := M.pp
  have h : M.q < (4 + (8 - M.m) * M.q) / (4 * M.p) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hm M.qp.le,
      congrArg (fun z => z * M.q) M.step]
  exact sub_pos.mpr (M.gq.trans h)

theorem low_k (hm : 4 / 5 ≤ M.m) (hk : M.k ≤ 1) : 0 < M.D := by
  have hp := M.pp
  have hn := M.mp
  have hh := minimum (k := M.k) hm
  unfold D Scalar.slope
  rw [sub_pos,lt_div_iff₀ (mul_pos hn hp)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * M.m by positivity)
  have ht : 0 ≤ (1 - M.k) * (M.q - M.g) :=
    mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr M.gq.le)
  rw [M.step]
  linarith only [mul_lt_mul_of_pos_right hh (add_pos zero_lt_one M.qp),
    mul_lt_mul_of_pos_right M.defect M.positive,
    mul_nonneg (sq_nonneg M.m) ht]

theorem high_k (hm : 4 / 5 ≤ M.m) (hk : 1 ≤ M.k) : 0 < M.D := by
  have hp := M.pp
  have hn := M.mp
  have hu := sub_nonneg.mpr M.high
  have hh : M.p ≤ 4 * M.m ^ 2 := by
    nlinarith only [M.step,hm]
  have h₁ : M.p * (2 - M.k) ≤ 4 * M.m * (M.k ^ 2 + M.m) := by
    linarith only [hh,mul_le_mul_of_nonneg_left hk hp.le,mul_nonneg hn.le (sq_nonneg M.k)]
  have h₂ : M.p * (2 - M.k) ≤ 4 * M.m * (M.k ^ 2 + (2 - M.k) * M.m) := by
    linarith only [mul_le_mul_of_nonneg_right hh hu,mul_nonneg hn.le (sq_nonneg M.k)]
  unfold D Scalar.slope
  rw [sub_pos,lt_div_iff₀ (mul_pos hn hp)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * M.m by positivity)
  linarith only [mul_lt_mul_of_pos_right M.defect hp,h₁,mul_le_mul_of_nonneg_right h₂ M.qp.le]

theorem Dp : 0 < M.D := by
  rcases le_total M.m (4 / 5) with h|h
  · exact M.low_end h
  rcases le_total M.k 1 with k|k
  · exact M.low_k h k
  exact M.high_k h k

end Model
end
end SPR.N9.Quartet

