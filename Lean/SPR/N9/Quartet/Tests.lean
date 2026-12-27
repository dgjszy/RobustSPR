import SPR.N9.Quartet.Remainder
import SPR.N9.Quartet.Positive
import SPR.N9.Quartet.Roots

/-!
# Sharp signs of the quintic at the four forced intervals
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Remainder

variable {L : Frame} {I : Plot L} {P : Bridge I} (K : Remainder P)

private theorem negative {t : ℝ} (ht : t ≤ I.β) (ha : I.a t * P.R t ≤ 0)
    (hh : t ≠ L.τ) (hp : 0 ≤ t) : K.C t < 0 := by
  have hs := ht.trans_lt I.βΩ
  have hy : 0 < I.Y t := mul_pos
    (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hh)) (add_pos_of_nonneg_of_pos hp I.gp))
    (sq_pos_of_ne_zero (sub_pos.mpr (hs.trans I.Ωw)).ne')
  have hb : I.b t < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg Plot.ζp (sub_neg.mpr hs)) (sub_pos.mpr (hs.trans I.ΩZ))
  apply neg_of_mul_neg_right _ (L.early (ht.trans_lt I.βu)).le
  rw [←K.first]
  exact add_neg_of_nonpos_of_neg ha (mul_neg_of_neg_of_pos hb hy)

theorem zero : K.C 0 < 0 := by
  have ha : I.a 0 < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr I.βp)
    (sub_pos.mpr (I.βp.trans I.βW))
  exact K.negative I.βp.le (mul_neg_of_neg_of_pos ha P.at_zero).le L.τp.ne le_rfl

theorem start : 0 < K.C L.τ := by
  have ha : I.a L.τ < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr I.τβ) (sub_pos.mpr (I.τβ.trans I.βW))
  apply pos_of_mul_pos_right _ (L.early L.τu).le
  rw [←K.first,show I.Y L.τ = 0 by simp [Plot.Y,Frame.core], mul_zero,add_zero]
  exact mul_pos_of_neg_of_neg ha P.at_start

theorem beta : K.C I.β < 0 :=
  K.negative le_rfl (by simp [Plot.a]) I.τβ.ne' I.βp.le

theorem omega : 0 < K.C I.Ω := by
  have ht := K.square I.Ω
  rw [show I.b I.Ω = 0 by simp [Plot.b],zero_pow (by decide : 2 ≠ 0),
    zero_mul,zero_add] at ht
  have hi := mul_pos (sq_pos_of_pos (I.apos I.βΩ I.ΩW)) I.at_omega
  exact pos_of_mul_pos_right (pos_of_mul_pos_right (ht.symm.trans_gt hi)
    (sq_nonneg _)) (L.positive (L.ypos.trans I.yΩ)).le

theorem finish : 0 < K.C L.w := by
  have ht := K.square L.w
  rw [show I.Y L.w = 0 by simp [Plot.Y,Frame.core],mul_zero,zero_add] at ht
  have hi := mul_pos (sq_pos_of_pos (I.apos (I.βΩ.trans I.Ωw) I.wW))
    (Plot.at_end (L := L))
  exact pos_of_mul_pos_right (pos_of_mul_pos_right (ht.symm.trans_gt hi)
    (sq_nonneg _)) (L.positive L.wp).le

theorem distant : K.C I.W < 0 := by
  have hy : 0 < I.Y I.W := I.corepos (L.wp.trans I.wW)
    (I.τβ.trans I.βW).ne' I.wW.ne'
  have hb : I.b I.W < 0 := mul_neg_of_pos_of_neg
    (mul_pos Plot.ζp (sub_pos.mpr I.ΩW)) (sub_neg.mpr I.ZW)
  apply neg_of_mul_neg_right _ (L.late (I.vΩ.trans I.ΩW)).le
  rw [←K.first,show I.a I.W = 0 by simp [Plot.a],zero_mul,zero_add]
  exact mul_neg_of_neg_of_pos hb hy
end Remainder

end
end SPR.N9.Quartet

