import SPR.N8.Vertical.Compare

/-!
# The three sign constraints on a lower polynomial
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

theorem reject {X₁ X₂ s : ℝ} (h₁ : X₁ ^ 2 = P.L.p) (h₂ : X₂ ^ 2 = P.M.p)
    (p₁ : 0 < X₁) (p₂ : 0 < X₂)
    (e₁ : ∀ t, 0 ≤ t → (X₁ - s * t) ^ 2 ≤ P.L.val t)
    (e₂ : ∀ t, 0 ≤ t → (X₂ - t) ^ 2 ≤ P.M.val t)
    (b : 0 ≤ (X₁ - s * P.b) * (X₂ - P.b)) (w : 0 ≤ (X₁ - s * P.w) * (X₂ - P.w)) : False := by
  let H := (C P.a-X)*(C P.b-X)*(C P.w-X)*(C P.y-X)-
    C P.scale*((C P.u-X)*(C P.v-X))*(C X₁-C s*X)*(C X₂-X)
  have he (t) : H.eval t = P.probe X₁ X₂ s t := by
    simp only [H,probe,line,pair,eval_sub,eval_mul,eval_X,eval_C]
  have hd : H.natDegree ≤ 4 := by unfold H; compute_degree
  have hj := P.yp.trans P.yj
  have ra := P.ri.trans P.ia
  have rb := ra.trans P.ab
  have rw' := rb.trans P.bw
  have wj := P.wy.trans P.yj
  have bj := P.bw.trans wj
  have hr : 0 ≤ line P.toLayout P.r := (mul_pos (mul_pos (mul_pos (sub_pos.mpr ra)
    (sub_pos.mpr rb)) (sub_pos.mpr rw')) (sub_pos.mpr (rw'.trans P.wy))).le
  have hj' : 0 ≤ line P.toLayout P.j := (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr (P.ab.trans bj)) (sub_neg.mpr bj))
    (sub_neg.mpr wj)) (sub_neg.mpr P.yj)).le
  have hu : 0 < line P.toLayout P.u := mul_pos (mul_pos (mul_pos_of_neg_of_neg
    (sub_neg.mpr (P.ab.trans P.bu)) (sub_neg.mpr P.bu))
    (sub_pos.mpr P.uw)) (sub_pos.mpr (P.uw.trans P.wy))
  apply alternating H hd (by rw [he]; exact P.probe_zero h₁ h₂ p₁ p₂) P.rp rb P.bu P.uw wj
  all_goals rw [he]
  · exact P.probe_bound (.inl (by simp [four])) P.rp.le hr (e₁ _ P.rp.le) (e₂ _ P.rp.le)
  · have hb : 0 < pair P.toLayout P.b :=
      mul_pos (sub_pos.mpr P.bu) (sub_pos.mpr (P.bu.trans P.uv))
    rw [probe,show line P.toLayout P.b = 0 by simp [line],mul_assoc]
    exact sub_nonpos.mpr (mul_nonneg (mul_pos P.scale_pos hb).le b)
  · simpa [probe,pair] using hu
  · have hw : 0 < pair P.toLayout P.w :=
      mul_pos_of_neg_of_neg (sub_neg.mpr P.uw) (sub_neg.mpr P.vw)
    rw [probe,show line P.toLayout P.w = 0 by simp [line],mul_assoc]
    exact sub_nonpos.mpr (mul_nonneg (mul_pos P.scale_pos hw).le w)
  · exact P.probe_bound (.inl (by simp [four])) hj.le hj' (e₁ _ hj.le) (e₂ _ hj.le)

end Sheets

end
end SPR.N8.Vertical
