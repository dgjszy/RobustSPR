import SPR.N9.Initial.First
import SPR.N9.Spaced.Large

/-!
# The long-distance alternative contradicts the same initial chord
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Front

variable {B : Data} (Z : Front B)


include Z

theorem small (hm : B.L.m < 0) (hd : B.L.p < B.L.m ^ 2) : B.L.p < B.y ^ 2 := by
  obtain ⟨I⟩ := B.interp
  obtain ⟨P⟩ := I.projection
  obtain ⟨R⟩ := P.coords
  by_contra! h
  obtain ⟨hz,hu,hM,_⟩ := Spaced.largeCase R h
  have ho := (Spaced.beyond I hz).1.trans_le R.yLe
  have he := (Spaced.readings R h).1
  have h₁ : 0 < B.L.p - B.u * B.v := by
    nlinarith only [h,mul_lt_mul_of_pos_right B.uv B.vpos,
      mul_pos (sub_pos.mpr B.vy) (add_pos B.ypos B.vpos)]
  have h₂ : B.u * (B.v - 2 * B.L.m) < B.L.p :=
    (mul_le_mul_of_nonneg_right hu (show 0 ≤ B.v - 2 * B.L.m by
      linarith only [hm,B.vpos])).trans_lt (Z.constant hm hd)
  have h₃ : 2 * B.v + B.u < R.Y := by linarith only [ho,hu]
  have h₄ : B.v + B.u < -2 * B.L.m := by linarith only [hM,hu,B.ypos]
  unfold Pair.val quad at he
  linarith only [he,mul_lt_mul_of_pos_left h₃ h₁,mul_lt_mul_of_pos_left h₂ B.vpos,
    mul_lt_mul_of_pos_left h₄ (mul_pos B.vpos B.upos)]

theorem square (hm : B.L.m < 0) (hd : B.L.p < B.L.m ^ 2) :
    (B.y - B.a) * (B.y - Z.b) < (B.a + Z.b) ^ 2 := by
  let m := min (-B.L.m) B.y
  have hl : B.y - (B.a + Z.b) < m := by
    unfold m
    exact lt_min (by linarith only [Z.largeNeg hm hd,hm])
      (sub_lt_self _ (add_pos B.apos Z.bp))
  have hq : B.L.p < m ^ 2 := by
    unfold m
    rcases le_total (-B.L.m) B.y with h|h
    · rw [min_eq_left h,neg_sq]
      exact hd
    rw [min_eq_right h]
    exact Z.small hm hd
  have hk : (B.y - (B.a + Z.b)) * (B.a + Z.b + 2 * m) + B.a * Z.b < m ^ 2 := by
    have h₀ : m ≤ -B.L.m := min_le_left _ _
    linarith only [Z.basic,hq,mul_le_mul_of_nonneg_left h₀ (sub_pos.mpr (Z.sum.trans B.vy)).le]
  have hh : m ≤ B.y := min_le_right _ _
  linarith only [hk,mul_nonneg (sub_nonneg.mpr hh)
    (show 0 ≤ 2 * (B.a + Z.b) + m - B.y by linarith only [hl,B.apos,Z.bp])]

end Front

end
end SPR.N9.Initial

