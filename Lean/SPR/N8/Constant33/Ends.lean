import SPR.N8.Constant33.Eliminate

/-!
# The constant comparison between its two extreme endpoints
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem O_bound : R.O < R.n * R.δ :=
  (lt_mul_of_one_lt_left H.Op H.Y1).trans (H.product.trans
    (mul_lt_mul_of_pos_right H.gn H.δp))

theorem residual_interval {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hl : 0 ≤ Small33.residual R.C R.U₀ R.m R.δ A B)
    (hr : 0 ≤ Small33.residual R.C R.U₀ R.m (R.n * R.δ) A B) :
    0 ≤ Small33.residual R.C R.U₀ R.m R.O A B := by
  have hd := sub_pos.mpr (H.dO.trans H.O_bound)
  have ho := sub_pos.mpr H.dO
  have hi := sub_pos.mpr H.O_bound
  have hn := H.np
  have hz := H.zp
  have hm := H.mp
  have hq : 0 < R.z ^ 3 * B * (R.n + 2) + R.m * R.n * (R.n + 2) * R.z * A := by positivity
  apply nonneg_of_mul_nonneg_right _ hd
  have h₀ := add_nonneg (mul_nonneg hi.le hl) (mul_nonneg ho.le hr)
  have h₁ := mul_pos (mul_pos (mul_pos hd ho) hi) hq
  simp only [Small33.residual, H.C_U, R.n_eq, R.E_eq] at h₀ ⊢
  linarith only [h₀, h₁]

theorem flat_sign {a : Bool} {A B : ℝ} (hs : R.C < 1)
    (he : Small33.prices a R.n R.m = (A, B)) (ha : 0 < A) (hb : 0 < B) :
    0 ≤ Small33.residual R.C R.U₀ R.m R.O A B := by
  have h := fun b => Small33.flat_nonneg a b H.Cp hs H.Upos H.U1 H.mp H.m1
  apply H.residual_interval ha hb
  · simpa only [Small33.flat, H.C_U, R.n_eq, R.δ_eq, he, Bool.false_eq_true, if_false]
      using h false
  · simpa only [Small33.flat, H.C_U, R.n_eq, R.δ_eq, he, if_true] using h true

theorem flat_eq {A B : ℝ} (hb : 0 < B) (hf : R.floor = A / B) :
    Small33.residual R.C R.U₀ R.m R.O A B =
      (R.I * (R.Ξ * R.z * (R.C + R.m) - R.V * R.D) - R.V ^ 2 - R.V * R.Ξ * R.m)*
      (R.n ^ 2 * R.z * (R.n + 2) * B) := by
  have hn := H.np
  have hz := H.zp
  have hd : R.D = R.C - R.z := by unfold Frame.D Frame.C Frame.z; ring
  simp only [Small33.residual, H.C_U, R.n_eq, R.E_eq, Frame.I, Frame.Ξ, Frame.V, hf, hd]
  field_simp

theorem no_level (h : R.Level) (hs : R.C < 1) : False := by
  obtain ⟨a, A, B, he, ha, hb, hf⟩ := H.choice
  have h₀ := H.flat_sign hs he ha hb
  rw [H.flat_eq hb hf] at h₀
  have hn := H.np
  have hz := H.zp
  exact (mul_neg_of_neg_of_pos (H.flat_necessary h)
    (by positivity : 0 < R.n ^ 2 * R.z * (R.n + 2) * B)).not_ge h₀

/-- Both possible slopes, including zero, are impossible. -/
theorem no_low (h : R.Low) : False := by
  rcases lt_or_ge 0 R.σ with hs|hs
  · exact H.no_finite h hs
  · exact H.no_level (H.level h hs) (H.low_short h)

end Valid

end
end SPR.N8.Tail33
