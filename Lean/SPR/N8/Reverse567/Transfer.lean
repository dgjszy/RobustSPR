import SPR.N8.Reverse567.LateY

/-!
# The same two positive residues at n and y
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def angle (B : Frame) := (B.p-B.n)*B.q/B.n

def fromLeft (B : Frame) (w t : ℝ) :=
  B.leftPole w / (B.p - B.h) * ((B.p - t) / (t - B.h) - B.angle / (B.q - B.h))

def fromRight (B : Frame) (w t : ℝ) :=
  B.rightPole w / (B.l - B.p) * (B.angle / (B.l - B.q) - (B.p - t) / (B.l - t))

def step (B : Frame) :=
  (B.δ - B.n) / (B.δ - B.y) * ((B.y - B.k) / (B.n - B.k))

theorem anglePos (B : Frame) : 0 < B.angle :=
  div_pos (mul_pos (sub_pos.mpr B.np') B.qp) B.np

theorem stepGt (B : Frame) : 1 < B.step := by
  have h₁ := (one_lt_div (sub_pos.mpr B.yδ)).mpr (sub_lt_sub_left B.ny B.δ)
  have h₂ := (one_lt_div (sub_pos.mpr B.kn)).mpr (sub_lt_sub_right B.ny B.k)
  exact h₁.trans (lt_mul_of_one_lt_right (zero_lt_one.trans h₁) h₂)

theorem stepPos (B : Frame) : 0 < B.step := zero_lt_one.trans B.stepGt

theorem splitValue (B : Frame) {t : ℝ} (w : ℝ) (hh : B.h < t) (hl : t < B.l) :
    B.valueAt w B.n - B.M w t = B.fromLeft w t - B.fromRight w t := by
  have h₁ := sub_pos.mpr B.hp'
  have h₂ := sub_pos.mpr (B.hp'.trans B.pq)
  have h₃ := sub_pos.mpr B.pl
  have h₄ := sub_pos.mpr B.ql
  have h₅ := sub_pos.mpr hh
  have h₆ := sub_pos.mpr hl
  unfold valueAt M sec fromLeft fromRight
  change _ - B.angle * _ - _ = _
  rw [← neg_sub B.p B.h,← neg_sub B.q B.h,← neg_sub t B.h]
  field_simp
  ring

variable {w : ℝ} (P : B.Pivot w)

include P

theorem Pivot.rightStep :
    B.fromRight w B.n < B.step * B.fromRight w B.y := by
  have hn := B.ny.trans B.yl
  have h₁ : (B.p-B.y)/(B.l-B.y) < (B.p-B.n)/(B.l-B.n) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr B.yl) (sub_pos.mpr hn)]
    linarith only [mul_pos (sub_pos.mpr B.ny) (sub_pos.mpr B.pl)]
  have h₂ : (B.p-B.n)/(B.l-B.n) < B.angle/(B.l-B.q) := by
    have hq := B.np'.trans B.pq
    have h₃ : B.p-B.n < B.angle := by
      rw [angle,lt_div_iff₀ B.np]
      exact mul_lt_mul_of_pos_left hq (sub_pos.mpr B.np')
    exact div_lt_div₀ h₃ (sub_lt_sub_left hq _).le B.anglePos.le (sub_pos.mpr B.ql)
  have hp := div_pos P.right (sub_pos.mpr B.pl)
  have h₃ := mul_lt_mul_of_pos_left (sub_lt_sub_left h₁ (B.angle/(B.l-B.q))) hp
  exact h₃.trans (lt_mul_of_one_lt_left (mul_pos hp (sub_pos.mpr (h₁.trans h₂))) B.stepGt)

include H

theorem Data.leftStep :
    B.step * B.fromLeft w B.y < B.fromLeft w B.n := by
  have hy := B.yj.trans B.jp
  have hn := H.strict_hn
  have hh := hn.trans B.ny
  have h₁ : (B.δ-B.n)/(B.δ-B.y) < (B.p-B.n)/(B.p-B.y) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr B.yδ) (sub_pos.mpr hy)]
    linarith only [mul_pos (sub_pos.mpr B.ny) (sub_pos.mpr (B.pN.trans B.Nδ))]
  have h₂ : (B.y-B.k)/(B.n-B.k) < (B.y-B.h)/(B.n-B.h) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr B.kn) (sub_pos.mpr hn)]
    linarith only [mul_pos (sub_pos.mpr B.ny) (sub_pos.mpr H.strict_kh)]
  have h₃ : B.step * ((B.p-B.y)/(B.y-B.h)) < (B.p-B.n)/(B.n-B.h) := by
    have h₄ := mul_lt_mul_of_pos h₁ h₂ (div_pos (sub_pos.mpr B.nδ) (sub_pos.mpr B.yδ))
      (div_pos (sub_pos.mpr hh) (sub_pos.mpr hn))
    refine (mul_lt_mul_of_pos_right h₄ (div_pos (sub_pos.mpr hy) (sub_pos.mpr hh))).trans_eq ?_
    have h₅ := sub_pos.mpr hy
    have h₆ := sub_pos.mpr hh
    field_simp
  have h₄ := lt_mul_of_one_lt_left (div_pos B.anglePos (sub_pos.mpr (B.hp'.trans B.pq)))
    B.stepGt
  unfold fromLeft
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (div_pos P.left (sub_pos.mpr B.hp'))
  linarith only [h₃,h₄]

/-- The n-row gap is larger by a factor fixed by three actual endpoint roots. -/
theorem Data.step :
    B.step * (B.valueAt w B.n - B.M w B.y) < B.valueAt w B.n - B.M w B.n := by
  rw [B.splitValue w (H.strict_hn.trans B.ny) B.yl,
    B.splitValue w H.strict_hn (B.ny.trans B.yl)]
  linarith only [P.rightStep,H.leftStep P]

end Frame

end
end SPR.N8.Reverse567
