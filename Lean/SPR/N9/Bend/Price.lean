import SPR.N9.Bend.Backward
import SPR.N9.Bend.Forward

/-!
# One auxiliary reading bounds the sum of all excesses
-/

namespace SPR.N9.Bend

noncomputable section



namespace Shape

variable (P : Shape)


theorem fwd_E_formula (i : ℕ) : P.E i (-P.x) =
    (1 + P.p * P.x) * (1 / 4) * P.B (-P.x) * (1 + P.n * P.x) ^ i := by
  unfold E
  rw [mul_neg,mul_neg,mul_neg,sub_neg_eq_add,sub_neg_eq_add]
  rw [show 1+ -(P.s * P.x) = 1 / 4 by linarith only [P.xs]]

theorem fwd_E_pos (i : ℕ) : 0 < P.E i (-P.x) := by
  rw [P.fwd_E_formula]
  exact mul_pos (mul_pos (mul_pos (Beam.line_pos P.xp P.pp.le) (by norm_num)) P.right_B)
    (pow_pos (Beam.line_pos P.xp P.np.le) _)

theorem paid (i : ℕ) (hi : i ≤ 4) : P.price i * P.A (-P.x) ≤ P.E i (-P.x) := by
  cases i with
  | zero =>
    rw [P.price_zero,zero_mul]
    exact (P.fwd_E_pos 0).le
  | succ k =>
    rw [P.price_succ]
    rcases le_or_gt (k * P.n : ℝ) P.g with hv|hv
    · rw [max_eq_left (sub_nonpos.mpr hv),mul_zero,zero_mul]
      exact (P.fwd_E_pos _).le
    rw [max_eq_right (sub_pos.mpr hv).le, P.fwd_E_formula,pow_succ]
    have hg : (k : ℝ) * P.n - P.g = k * P.n + P.δ - P.s := by unfold g; ring
    have hp := P.right_B
    have hd := Beam.line_pos P.xp P.dp.le
    have hn := Beam.line_pos P.xp P.np.le
    have hz := Beam.line_pos P.xp P.pp.le
    have ht := Cost.charge P.xp P.x1 P.xs P.np P.nh P.s1 P.dp P.d1
      (by omega : k ≤ 3) (hg ▸ sub_pos.mpr hv)
    have hh := mul_le_mul_of_nonneg_right ht
      (mul_pos (mul_pos (add_pos P.pp one_pos) hp) hn).le
    have hu := mul_le_mul_of_nonneg_right P.fwd_A
      (mul_pos (add_pos P.pp one_pos) (sub_pos.mpr hv)).le
    have hl : (P.p + 1) * P.x ≤ 1 + P.p * P.x := by linarith only [P.x1]
    have hw := mul_le_mul_of_nonneg_right hl
      (mul_pos (mul_pos hp (pow_pos hn (k + 1))) hd).le
    simp only [Beam.line,pow_succ] at hw hh
    rw [hg] at hu ⊢
    apply le_of_mul_le_mul_right _ hd
    unfold Beam.line
    linarith only [hu,hh,hw]

end Shape

end
end SPR.N9.Bend

