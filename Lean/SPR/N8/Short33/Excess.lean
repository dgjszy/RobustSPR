import SPR.N8.Short33.Denominators

/-!
# Excluding the positive - slope comparison on the low branch
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem excess_eq {l h A B : ℝ} (hl : 0 < l) (hh : 0 ≤ h) (ha : 0 < A) (hb : 0 < B)
    (hf : R.floor = A / B) :
    Small33.excess R.C R.U₀ R.w R.m l h A B =
      R.margin (l / (l + h)) (l / (l + h) * R.tA) * R.D₁ l h A B * R.D₂ l h := by
  rw [Frame.margin, H.den₁ hl hh hb hf, H.den₂ hl hh]
  have h₁ := H.D₁p hl hh ha hb
  have h₂ := H.D₂p hl hh
  have he : Small33.excess R.C R.U₀ R.w R.m l h A B =
      (R.z * (1 + R.w) + R.U₀ * R.w * R.m - R.C) * R.D₁ l h A B * R.D₂ l h +
      R.C * ((l * A - h * (R.U₀ * R.δ * B)) * R.E * R.D₂ l h - R.D₁ l h A B * R.rem l h) := by
    unfold Small33.excess
    simp only [H.C_U, R.n_eq, R.E_eq, R.δ_eq]
    rfl
  rw [he]
  field_simp
  ring

theorem no_finite (h : R.Low) (hs : 0 < R.σ) : False := by
  obtain ⟨a, A, B, he, ha, hb, hf⟩ := H.choice
  have ht := H.necessary_margin (mul_pos H.lowA_pos H.tA_pos) (H.low_demand h hs)
  have hh := mul_pos (by norm_num : (0:ℝ) < 7) H.wp
  have hl : (0:ℝ) < 10 := by norm_num
  have hf₁ := H.D₁p hl hh.le ha hb
  have hf₂ := H.D₂p hl hh.le
  have hn := Small33.finite_nonneg a H.Cp (H.low_short h) H.Upos H.U1 H.wp H.w1 H.mp H.m1
  unfold Small33.finite at hn
  simp only [H.C_U, R.n_eq, he] at hn
  rw [H.excess_eq hl hh.le ha hb hf] at hn
  exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hf₁) hf₂).not_ge hn

end Valid

end
end SPR.N8.Tail33
