import SPR.N8.Tail56.Scalar
import SPR.N8.Tail56.Good
import SPR.N8.Five.Fraction

/-!
# The two endpoint derivatives of each linear fractional factor
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

theorem linear (hc : 0 < T.c) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hx : b ≤ T.x) :
    T.Good (Five.frac a b) := by
  let w := (T.m-a)/(T.p-a)
  have hm := (hb.trans hx).trans_lt T.xm
  have hp := hm.trans T.mp
  have hw : 0 < w := div_pos (sub_pos.mpr hm) (sub_pos.mpr hp)
  have h₁ : T.χ ≤ w := by
    rcases (hb.trans hx).eq_or_lt with h|h
    · unfold w χ
      rw [h]
    exact (Five.fracFront T.mp h T.xm).le
  have h₂ : w ≤ T.z := by
    unfold w z
    rw [div_le_div_iff₀ (sub_pos.mpr hp) T.ph]
    linarith only [mul_nonneg ha (sub_pos.mpr T.mp).le]
  have h₃ : T.z-1+T.l ≤ T.l*w := by
    have := T.ph
    have := sub_pos.mpr hp
    unfold z l gap w
    field_simp
    linarith only [mul_pos (sub_pos.mpr ((hb.trans hx).trans_lt T.xo)) (sub_pos.mpr T.mp)]
  have hn := Five.fraction T.xm T.mp T.gp hb hx
  have hd : 0 ≤ (b-a)/(T.m-a)^2 := div_nonneg (sub_nonneg.mpr hb) (sq_nonneg _)
  refine ⟨hn.1,hn.2.1,_,_,Five.fracDerivative hm b,Five.fracDerivative hp b,
    div_nonneg (sub_nonneg.mpr hb) (sq_nonneg _),?_⟩
  rw [max_eq_left hd]
  have ht := T.scalar hc h₂ h₃
  have h₄ := T.gp
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ T.cp.le h₁ 2) (mul_pos hc h₄).le) hd)
  have hv := sub_pos.mpr hm
  have hy := sub_pos.mpr hp
  have := T.ph
  unfold Five.frac w
  simp only [l,z,w] at ht
  field_simp at ht ⊢
  simp only [zero_mul] at ht
  linarith only [mul_nonneg (sub_nonneg.mpr hb) ht]

end Meter

end
end SPR.N8.Tail56
