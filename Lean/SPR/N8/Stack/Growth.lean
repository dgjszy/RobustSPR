import SPR.N8.Stack.Cap

/-!
# Increasing the net margin to the end of the chord
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

theorem exact_cost : B.Ξ * B.margin = B.tailCost := div_mul_cancel₀ _ B.mp'.ne'

theorem above : B.Ξ * (1 - B.frame.y) ≤ B.tailCost := by
  have hu := mul_lt_mul_of_pos_left B.th B.frame.zp
  rw [B.zy] at hu
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hu.le 1) B.Ξp.le).trans_eq B.exact_cost

theorem value : B.frame.E = B.tailCost / (1 - B.frame.y) := by
  unfold Scale.E tailCost
  ring

theorem ceiling : B.Ξ ≤ B.frame.E := by
  rw [B.value,le_div_iff₀ (sub_pos.mpr B.frame.yt)]
  exact B.above

theorem adjusted {l : ℝ} (hl : 0 ≤ l) (ha : l ≤ B.Ξ) :
    B.Ξ - l ≤ B.frame.D l * (1 + l * B.t) := by
  have h₁ := B.above.trans (mul_le_of_le_one_right B.frame.zp.le B.frame.gt.le)
  have h₂ := (mul_le_mul_of_nonneg_right ha (sub_pos.mpr B.frame.yt).le).trans h₁
  have h₃ := mul_le_mul h₂ (sub_le_self B.Ξ hl) (sub_nonneg.mpr ha) B.frame.zp.le
  have h₄ : (B.Ξ-l)*(1-B.frame.y)*(1+B.h*l) ≤
      (B.tailCost-l*(1-B.frame.y))*(1+l*B.t) := by
    rw [← B.exact_cost]
    have he := B.zy
    unfold margin
    rw [← he] at h₃ ⊢
    linarith only [mul_le_mul_of_nonneg_left h₃ (sub_pos.mpr B.th).le,
      mul_nonneg (mul_nonneg (mul_nonneg B.frame.zp.le B.Ξp.le)
        (sub_pos.mpr B.th).le) (mul_nonneg hl B.tp.le)]
  rw [Scale.D,B.value,B.fh]
  have hd := sub_pos.mpr B.frame.yt
  have ht := B.hp
  field_simp
  linarith only [h₄]

theorem left_cut : (B.h - B.t) * B.Ξ ≤ B.frame.δ := by
  have he : B.h-B.t ≤ B.h*B.margin := by
    unfold margin
    linarith only [mul_le_mul_of_nonneg_right
      (B.zy.trans_le B.frame.yt.le) B.tp.le]
  refine (mul_le_mul_of_nonneg_right he B.Ξp.le).trans_eq ?_
  rw [mul_assoc,mul_comm B.margin,B.exact_cost,tailCost,Scale.δ,← B.zy]
  ring

end Model

end
end SPR.N8.Stack
