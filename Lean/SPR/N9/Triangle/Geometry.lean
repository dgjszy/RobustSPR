import SPR.N9.Triangle.Ratio

/-!
# Reading the two triangle fees from the physical low roots

All roots are divided by the second reference root. No position of
a contact or of a root at infinity is needed in this comparison.
-/

noncomputable section
namespace SPR.N9.Triangle

def credit (R P e : ℝ) := 1 + (e - R) + min ((1 - P) / 2) (1 - P - R)
def cost (R P e : ℝ) := 12 / 17 * credit R P e

structure Geometry (R P η e N g H : ℝ) : Prop where
  pos : 0 < R
  low : R < η
  high : η < e
  upper : e < P
  span : P + R < 1
  odd : 1 - P - R + (e - η) ≤ N
  even : P * R ≤ (1 - P - R) * N
  fourth : N ≤ g * (N + (P + R - e))
  early : 12 * ((1 + (e - η) + min ((1 - P) / 2) (1 - P - R)) * η) ≤ 17 * H * R

namespace Geometry
variable {R P η e N g H : ℝ} (h : Geometry R P η e N g H)
include h

theorem rp : R < P := h.low.trans (h.high.trans h.upper)
theorem unit : R < 1 := by linarith only [h.span,h.pos,h.rp]
theorem deficit : 0 < 1 - P - R := by linarith only [h.span]
theorem amount : R ≤ N :=
  outer h.pos h.rp h.span h.even (by linarith only [h.odd,h.high])

theorem price_pos : 0 < g := by
  have hn := h.pos.trans_le h.amount
  exact pos_of_mul_pos_left (hn.trans_le h.fourth)
    (by linarith only [hn,h.pos,h.upper])

theorem extra : 0 ≤ min ((1 - P) / 2) (1 - P - R) :=
  le_min (by linarith only [h.span,h.pos]) h.deficit.le

theorem positive : 0 < cost R P e := by
  unfold cost credit
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
    (add_pos one_pos (sub_pos.mpr (h.low.trans h.high))) h.extra)

theorem pay : cost R P e ≤ H := by
  apply le_of_mul_le_mul_right _ h.pos
  unfold cost credit
  linarith only [h.early,mul_pos (sub_pos.mpr h.low) (sub_pos.mpr h.unit),
    mul_pos (sub_pos.mpr h.low) (sub_pos.mpr h.high),
    mul_nonneg (sub_pos.mpr h.low).le h.extra]

theorem large :
    cost R P e * ((1 - P - R + (e - R)) / (1 - R)) ≤ H * g := by
  let C := 1 + (e - η) + min ((1 - P) / 2) (1 - P - R)
  have hc : 1 ≤ C := by unfold C; linarith only [h.high,h.extra]
  have he : 0 < 1 - P - R + (e - R) :=
    add_pos h.deficit (sub_pos.mpr (h.low.trans h.high))
  have ht := offset h.pos h.amount
    (show 0 < P + R - e by linarith only [h.pos,h.upper])
    (show P + R - e ≤ 1 - R by linarith only [h.span,h.high,h.low])
    (sub_pos.mpr h.low).le hc he (by ring) (by linarith only [h.odd]) h.fourth
  have hf := mul_le_mul_of_nonneg_left h.early
    (mul_pos (sub_pos.mpr h.unit) h.price_pos).le
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr h.unit)]
  apply le_of_mul_le_mul_left _ h.pos
  unfold C at ht
  unfold cost credit
  linarith only [ht,hf]

theorem product (w : Bool) (hw : region w R P) :
    cost R P e * cover w R P ((P - e) / (P - R)) ≤ H * g ∧ loss w R P ≤ (1 - e) * g := by
  have hs := sub_pos.mpr h.rp
  have hr := sub_pos.mpr h.unit
  cases w
  · have ht := tight h.pos h.rp h.span h.upper hw h.even h.fourth
    simp only [cover,loss,Bool.false_eq_true,if_false,mul_div_cancel₀ _ hs.ne',sub_sub_cancel]
    exact ⟨mul_le_mul h.pay ((div_le_iff₀ hr).mpr (by linarith only [ht.1]))
      (div_nonneg ((h.pos.trans h.low).trans h.high).le hr.le) (h.positive.le.trans h.pay),
      (div_le_iff₀ hr).mpr (by linarith only [ht.2])⟩
  · simp only [cover,loss,if_true,mul_div_cancel₀ _ hs.ne']
    constructor
    · rw [show 1 - 2 * R - (P - e) = 1 - P - R + (e - R) by ring]
      exact h.large
    · have hh := sub_pos.mpr (show e < 1 by linarith only [h.upper,h.span,h.pos])
      have hn := h.pos.trans_le h.amount
      apply le_of_mul_le_mul_right _ (show 0 < N + (P + R - e) by
        linarith only [hn,h.pos,h.upper])
      linarith only [mul_le_mul_of_nonneg_left h.fourth hh.le,
        mul_nonneg (show 0 ≤ P + R - e by linarith only [h.upper,h.pos])
          (show 0 ≤ N - (1 - P - R) by linarith only [h.high,h.odd])]

end Geometry
end SPR.N9.Triangle
end
