import SPR.N8.Long33.Poles

/-!
# Transferring the seventh contact to the odd terminal root
-/

namespace SPR.N8.Tail33

noncomputable section

open Lane33

namespace Frame

def fromLeft (B : Frame) (t : ℝ) :=
  B.left / (B.p - B.h) * ((B.p - t) / (t - B.h) - B.angle / (B.q - B.h))

def fromRight (B : Frame) (t : ℝ) :=
  B.right / (B.l - B.p) * (B.angle / (B.l - B.q) - (B.p - t) / (B.l - t))

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem splitValue {t : ℝ} (hh : B.h < t) (hl : t < B.l) :
    B.intercept - B.M t = B.fromLeft t - B.fromRight t := by
  have h₁ := sub_pos.mpr H.hpt
  have h₂ := sub_pos.mpr (H.hpt.trans H.pq)
  have h₃ := sub_pos.mpr H.pl
  have h₄ := sub_pos.mpr H.ql
  have h₅ := sub_pos.mpr hh
  have h₆ := sub_pos.mpr hl
  unfold Frame.intercept Frame.M Frame.slope Frame.fromLeft Frame.fromRight
  rw [← neg_sub B.p B.h, ← neg_sub t B.h]
  field_simp
  ring


theorem rightStep :
    B.fromRight B.n < B.step * B.fromRight B.y := by
  have hn := H.ny.trans H.yl
  have h₁ : (B.p - B.y) / (B.l - B.y) < (B.p - B.n) / (B.l - B.n) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr H.yl) (sub_pos.mpr hn)]
    linarith only [mul_pos (sub_pos.mpr H.ny) (sub_pos.mpr H.pl)]
  have h₂ : (B.p - B.n) / (B.l - B.n) < B.angle / (B.l - B.q) := by
    have hq := H.npt.trans H.pq
    have h₃ := H.angle_gt
    exact div_lt_div₀ h₃ (sub_lt_sub_left hq _).le H.angle_pos.le (sub_pos.mpr H.ql)
  have hp := div_pos H.right_pos (sub_pos.mpr H.pl)
  have h₃ := mul_lt_mul_of_pos_left (sub_lt_sub_left h₁ (B.angle / (B.l - B.q))) hp
  exact h₃.trans (lt_mul_of_one_lt_left (mul_pos hp (sub_pos.mpr (h₁.trans h₂))) H.stepGt)


theorem leftStep :
    B.step * B.fromLeft B.y < B.fromLeft B.n := by
  have hy := H.yj.trans H.jp
  have hn := H.hn
  have hh := hn.trans H.ny
  have h₁ : (B.δ - B.n) / (B.δ - B.y) < (B.p - B.n) / (B.p - B.y) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr H.yδ) (sub_pos.mpr hy)]
    linarith only [mul_pos (sub_pos.mpr H.ny) (sub_pos.mpr (H.pδ))]
  have h₂ : (B.y - B.k) / (B.n - B.k) < (B.y - B.h) / (B.n - B.h) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr H.kn) (sub_pos.mpr hn)]
    linarith only [mul_pos (sub_pos.mpr H.ny) (sub_pos.mpr H.kh)]
  have h₃ : B.step * ((B.p - B.y) / (B.y - B.h)) < (B.p - B.n) / (B.n - B.h) := by
    have h₄ := mul_lt_mul_of_pos h₁ h₂ (div_pos (sub_pos.mpr H.nδ) (sub_pos.mpr H.yδ))
      (div_pos (sub_pos.mpr hh) (sub_pos.mpr hn))
    refine (mul_lt_mul_of_pos_right h₄ (div_pos (sub_pos.mpr hy) (sub_pos.mpr hh))).trans_eq ?_
    have h₅ := sub_pos.mpr hy
    have h₆ := sub_pos.mpr hh
    field_simp
  have h₄ := lt_mul_of_one_lt_left (div_pos H.angle_pos (sub_pos.mpr (H.hpt.trans H.pq)))
    H.stepGt
  unfold Frame.fromLeft
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (div_pos H.left_pos (sub_pos.mpr H.hpt))
  linarith only [h₃, h₄]

/-- The n-row gap is larger by a factor fixed by three actual endpoint roots. -/
theorem step :
    B.step * (B.intercept - B.M B.y) < B.intercept - B.M B.n := by
  rw [H.splitValue (H.hn.trans H.ny) H.yl,
    H.splitValue H.hn (H.ny.trans H.yl)]
  linarith only [H.rightStep, H.leftStep]

end Valid

end
end SPR.N8.Tail33
