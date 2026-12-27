import SPR.N8.Tail56.Short
import SPR.N8.Tail56.Budget

/-!
# A uniform five-unit bound for the two possible slope losses
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

private theorem product {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : a + b + c ≤ 17 / 4) : a * b * c ≤ 4 := by
  have low {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
      (hh : x+y+z ≤ 17/4) (hl : x ≤ 17/12) : x*(y*z) ≤ 4 := by
    have h₁ : y+z ≤ 13/4 := by linarith only [hx,hh]
    have h₂ : y*z ≤ 169/64 := by
      nlinarith only [sq_nonneg (y-z),
        mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 13/4+(y+z) by linarith)]
    nlinarith only [mul_le_mul hl h₂ (by have := one_le_mul_of_one_le_of_one_le hy hz; linarith)
      (by norm_num)]
  by_cases h : a ≤ 17/12
  · rw [mul_assoc]
    exact low ha hb hc he h
  by_cases i : b ≤ 17/12
  · rw [mul_comm a b,mul_assoc]
    exact low hb ha hc (by linarith) i
  rw [mul_comm]
  exact low hc ha hb (by linarith) (by linarith)

theorem five (hs : B.L.m * B.v ≤ B.L.p) :
    deficit B * R.Y ≤ 4 := by
  rcases le_total R.Y (4*B.v) with h|h
  · linarith only [mul_le_mul_of_nonneg_left h (dn B),ceiling R hs]
  apply (budget R).trans
  apply product (step B.τp.le I.tb I.bu B.uv).1 (step le_rfl R.pf R.fu B.uv).1
    (step B.τp.le R.tg R.gu B.uv).1
  apply (short R hs).trans
  have hh : B.v/R.Y ≤ 1/4 := by rw [div_le_iff₀ R.yPos]; linarith
  linarith only [hh,ceiling R hs]

end
end SPR.N8.Tail56
