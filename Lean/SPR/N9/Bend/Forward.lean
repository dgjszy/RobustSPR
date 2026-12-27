import SPR.N9.Bend.Square

/-!
# High-root differences pay for the forward comparison on the same data
-/

namespace SPR.N9.Bend

noncomputable section



namespace Shape

variable (P : Shape)


theorem right_V : 0 < 1 - P.V * P.x := P.at_right P.V1
theorem right_H : 0 < 1 - P.H * P.x := P.at_right (P.HD.trans (P.DV.trans P.V1))
theorem right_L : 0 < 1 - P.L * P.x :=
  P.at_right (P.LJ.trans (P.JH.trans (P.HD.trans (P.DV.trans P.V1))))
theorem right_M : 0 < 1 - P.M * P.x :=
  P.at_right (P.ML.trans (P.LJ.trans (P.JH.trans (P.HD.trans (P.DV.trans P.V1)))))
theorem right_Q : 0 < 1 - P.Q * P.x :=
  P.at_right (P.QM.trans (P.ML.trans (P.LJ.trans (P.JH.trans (P.HD.trans (P.DV.trans P.V1))))))

theorem right_B : 0 < P.B (-P.x) := by
  rw [B,mul_neg,mul_neg,← sub_eq_add_neg,← sub_eq_add_neg]
  exact mul_pos P.right_H P.right_L

theorem right_A : 0 < P.A (-P.x) := by
  have ht := Beam.line_pos P.xp P.τn
  have hp := mul_pos (mul_pos (mul_pos (sub_pos.mpr P.x1) P.right_V) P.right_M) P.right_Q
  simp only [A,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  exact mul_pos ht (pow_pos hp 2)

theorem fwd_product :
    (1 - P.V * P.x) ^ 2 * (1 - P.M * P.x) * (1 + P.δ * P.x) ≤ P.B (-P.x) := by
  have hz : 1 * (1 + 0 * P.x) ≤ 1 := by norm_num
  have h₁ := forward hz P.xp one_pos le_rfl P.hpos.le (P.HD.trans P.DV).le P.right_V
  have hn := P.JH.trans (P.HD.trans P.DV)
  have hl := P.LJ.trans hn
  have h₂ := forward h₁ P.xp (by rw [one_mul]; exact P.right_V) (by linarith only [P.HD,P.DV])
    P.lpos.le hl.le P.right_V
  have h₃ := forward h₂ P.xp (by rw [one_mul]; exact mul_pos P.right_V P.right_V)
    (by linarith only [P.HD,P.DV,hl]) le_rfl P.mpos.le P.right_M
  have hu : P.δ ≤ 0 + P.V - P.H + P.V - P.L + P.M - 0 := by
    unfold δ
    linarith only [P.DV,hn,P.QM,P.ZQ]
  simp only [one_mul,zero_mul,sub_zero] at h₃
  have hp := mul_pos (pow_pos P.right_V 2) P.right_M
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu P.xp.le) hp.le
  simp only [B,mul_neg,← sub_eq_add_neg]
  linarith only [he,h₃]

theorem fwd_A :
    P.A (-P.x) * (1 + P.δ * P.x) ≤ (1 + P.n * P.x) * (1 - P.x) ^ 2 * P.B (-P.x) := by
  have hq : (1 - P.M * P.x) * (1 - P.Q * P.x) ^ 2 ≤ 1 :=
    mul_le_one₀ (sub_le_self _ (mul_pos P.mpos P.xp).le) (sq_nonneg _)
      (pow_le_one₀ P.right_Q.le (sub_le_self _ (mul_pos P.qpos P.xp).le))
  have hh := mul_le_of_le_one_right (Beam.line_pos P.xp P.τn).le hq
  have hu := hh.trans (show Beam.line P.x P.τ ≤ 1 + P.n * P.x by
    unfold Beam.line; linarith only [mul_le_mul_of_nonneg_right P.τh P.xp.le])
  have hp := mul_pos (mul_pos (pow_pos P.right_V 2) P.right_M)
    (Beam.line_pos P.xp P.dp.le)
  have hr := mul_le_mul hu P.fwd_product hp.le (Beam.line_pos P.xp P.np.le).le
  simp only [Beam.line] at hr
  simp only [A,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  convert mul_le_mul_of_nonneg_left hr (sq_nonneg (1 - P.x)) using 1 <;> ring

end Shape

end
end SPR.N9.Bend

