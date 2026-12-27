import SPR.N9.Spur.Sum

/-!
# Isolating the first interpolated root in the slow branch
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

open SPR.N8.Tail56 (step)
private theorem triple_le {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : a + b + c ≤ 17 / 4) : a * b * c ≤ 4 := by
  have low {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
      (hh : x + y + z ≤ 17 / 4) (hl : x ≤ 17 / 12) : x * (y * z) ≤ 4 := by
    have h₁ : y + z ≤ 13 / 4 := by linarith only [hx,hh]
    have h₂ : y * z ≤ 169 / 64 := by
      nlinarith only [sq_nonneg (y - z),
        mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 13 / 4 + (y + z) by linarith)]
    nlinarith only [mul_le_mul hl h₂ (by have := one_le_mul_of_one_le_of_one_le hy hz; linarith)
      (by norm_num)]
  by_cases h : a ≤ 17 / 12
  · rw [mul_assoc]
    exact low ha hb hc he h
  by_cases i : b ≤ 17 / 12
  · rw [mul_comm a b,mul_assoc]
    exact low hb ha hc (by linarith) i
  rw [mul_comm]
  exact low hc ha hb (by linarith) (by linarith)

theorem five (hs : B.L.m * B.v ≤ B.L.p) :
    debit I * R.Y ≤ 4 := by
  rcases le_total R.Y (4 * B.v) with h|h
  · linarith only [mul_le_mul_of_nonneg_left h (dn I),ceiling R hs]
  apply (budget R).trans
  apply triple_le (step B.τp.le I.tb I.bu B.uv).1 (step le_rfl R.pf R.fu B.uv).1
    (step B.τp.le R.tg R.gu B.uv).1
  apply (sumCap R hs).trans
  have hh : B.v / R.Y ≤ 1 / 4 := by rw [div_le_iff₀ R.yPos]; linarith
  linarith only [hh,ceiling R hs]

theorem major (hs : B.L.m * B.v ≤ B.L.p) :
    charged I * mid (B := B) I.β < (R.Y + (B.v - B.u)) / R.Y := by
  have hh := (div_pos B.upos B.vpos).trans_le (base R hs)
  have ha := mul_pos hh (zero_lt_one.trans (middle I.tb I.bu))
  have hb := lt_mul_of_one_lt_right ha R.frontOne
  exact ((hb.trans (lt_mul_of_one_lt_right (ha.trans hb) (middle R.tg R.gu))).trans_le R.ratio')

theorem isolate (hs : B.L.m * B.v ≤ B.L.p) :
    R.Y * (I.β - B.τ) < 5 * ((B.u - B.τ) * (B.v - B.τ)) := by
  have h := (mul_le_mul_of_nonneg_right (bottom R hs)
    (zero_lt_one.trans (middle I.tb I.bu)).le).trans_lt (major R hs)
  rw [mid,← mul_div_assoc,div_lt_div_iff₀
    (mul_pos (sub_pos.mpr B.τv) (sub_pos.mpr I.bu)) R.yPos] at h
  have hh : R.Y * (I.β - B.τ) < (1 + debit I * R.Y) * ((B.u - B.τ) * (B.v - I.β)) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
    linarith only [h,mul_nonneg (sq_nonneg (B.v - B.u)) (sub_pos.mpr I.tb).le]
  linarith only [hh,mul_le_mul_of_nonneg_right (five R hs)
    (mul_pos (sub_pos.mpr B.τu) (sub_pos.mpr I.bv)).le,
    mul_pos (sub_pos.mpr B.τu) (sub_pos.mpr I.tb)]


end Coordinates
end
end SPR.N9.Spur

