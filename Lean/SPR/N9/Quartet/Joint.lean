import SPR.N9.Quartet.Ratio

/-!
# A second payment from the cubic coefficient, retaining the quartic part
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Remainder

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} (K : Remainder P)


open Plot

theorem third_payment :
    L.p * (L.m - L.v) * I.e * I.q * I.g₀ * L.W.coeff 3 <
      K.amount * (1 + L.W.coeff 4) / I.basic := by
  obtain ⟨R⟩ := P.roots
  have hp := L.pp
  have hm := L.mpos
  have he := I.ep
  have hq := I.qp
  have hs := sub_pos.mpr L.vp
  have hh : I.g₀ < R.loss := by
    linarith only [R.higher,one_div_pos.mpr (sub_pos.mpr (L.vp.trans I.pW))]
  have h₁ : L.p ^ 3 * L.W.coeff 3 * I.g₀ ≤ L.W.eval L.p * R.loss := by
    have hu : L.p ^ 3 * L.W.coeff 3 ≤ L.W.eval L.p := by
      linarith only [(L.pieces hp).1,mul_nonneg (pow_pos hp 4).le (L.odd.coeff 4)]
    exact mul_le_mul hu hh.le I.gpos.le (L.positive hp).le
  rw [lt_div_iff₀ I.basic_pos,basic,←mul_div_assoc,div_lt_iff₀ hm]
  apply lt_of_mul_lt_mul_left _ hp.le
  have hu := L.odd.coeff 3
  have hv := I.gpos
  linarith only [mul_lt_mul_of_pos_right (K.scaled R) hm,
    mul_le_mul_of_nonneg_right h₁ (show 0 < I.e * I.q ^ 2 * (L.p - L.v) * L.m by positivity).le,
    mul_le_mul_of_nonneg_right (middle_step L).le
      (show 0 ≤ L.p ^ 3 * L.W.coeff 3 * I.g₀ * I.e * I.q ^ 2 by positivity)]


theorem remainder_payment (I : Plot L) :
    (L.m - L.v) * I.q * I.total * I.g₀ < L.m * (I.q - I.defect) := by
  have ht := mul_pos (sub_pos.mpr L.vp) I.jp
  have hv := mul_pos (sub_pos.mpr L.vp) I.qp
  have hn := mul_pos I.gpos (sq_pos_of_pos (add_pos zero_lt_one hv))
  have h : I.g₀ * (1 + (L.p - L.v) * I.q) ^ 2 < I.q - I.defect := by
    have h₀ := I.toll
    unfold loss load at h₀
    have hh := one_le_pow₀ (n := 2) (le_add_of_nonneg_right ht.le)
    linarith only [h₀,mul_le_mul_of_nonneg_left hh hn.le,
      mul_pos I.jp (show 0 < 1 + 2 * (L.p - L.v) * I.q by linarith only [hv])]
  linarith only [mul_lt_mul_of_pos_left h L.mpos,mul_lt_mul_of_pos_right I.distance I.gpos]

theorem joint :
    I.share < K.amount / I.basic + L.m * L.p * I.e * (I.q - I.defect) := by
  have hw : I.W < L.W.coeff 3 + (1 + L.W.coeff 4) * I.total := by
    linarith only [I.third,I.βp,L.xp,L.ypos]
  have hp := L.pp
  have hs := sub_pos.mpr L.vm
  have he := I.ep
  have hq := I.qp
  have hg := I.gpos
  have hz : 0 < 1 + L.W.coeff 4 := ζp
  apply lt_of_mul_lt_mul_right _ hz.le
  rw [add_mul,div_mul_eq_mul_div]
  linarith only [I.size,K.third_payment,
    mul_lt_mul_of_pos_left hw (show 0 < L.p * (L.m - L.v) * I.e * I.q * I.g₀ by positivity),
    mul_lt_mul_of_pos_right (remainder_payment I) (mul_pos (mul_pos hp he) hz)]

end Remainder

end
end SPR.N9.Quartet

