import SPR.N8.Tail56.Up
import SPR.N8.Tail56.Test
import SPR.N8.Tail56.Cap

/-!
# An upper test at the right terminal contact
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

def w (B : Data) := B.m/B.l
def z (B : Data) := B.m/B.p

theorem wp (B : Data) : 0 < w B := div_pos B.pm' B.lpos
theorem zp (B : Data) : 0 < z B := div_pos B.pm' B.ppos
theorem wz (B : Data) : w B < z B := div_lt_div_of_pos_left B.pm' B.ppos B.pl
theorem z1 (B : Data) : z B < 1 := (div_lt_one B.ppos).mpr B.mp

theorem rel :
    min (2 * B.p / (B.p - I.Ω)) (mean B.D B.p) < (2 - z B) / (1 - z B) - w B / (z B - w B) := by
  have hp := B.hm.trans B.mp
  have hv := rightSlope I (curve B false hp B.pl)
  have ht : 0 < test B false B.p := by
    have := B.dp
    have := B.ew.pos _ B.ppos
    have := sub_pos.mpr hp
    have := sub_pos.mpr B.pl
    have := B.ppos
    simp only [test,shift,Bool.false_eq_true,if_false]
    positivity
  have hh := le_of_mul_le_mul_right (show min (2*B.p/(B.p-I.Ω)) (mean B.D B.p)*test B false B.p ≤
      (B.p*(1/(B.p-B.h)+1/(B.p-B.l)+slope B.E B.p-↑(pow false)/B.p))*test B false B.p by
        exact hv.trans_eq (by ring)) ht
  have h₁ : (2-z B)/(1-z B) = 1+B.p/(B.p-B.m) := by
    have := B.ppos
    have := sub_pos.mpr B.mp
    unfold z
    field_simp
    ring
  have h₂ : w B/(z B-w B) = B.p/(B.l-B.p) := by
    have := B.ppos
    have := B.pm'
    have := B.lpos
    have := sub_pos.mpr B.pl
    unfold w z
    field_simp
  have hg := div_lt_div_of_pos_left B.ppos (sub_pos.mpr B.mp) (sub_lt_sub_left B.hm B.p)
  rw [h₁,h₂]
  rw [← neg_sub B.l B.p,div_neg] at hh
  rw [mul_sub,mul_add,mul_add,mul_one_div,mul_neg,mul_one_div,
    mul_div_cancel₀ _ B.ppos.ne',show (↑(pow false) : ℝ) = 3 by norm_num [pow]] at hh
  linarith only [hh,quartic B.ew B.ppos,hg]

end
end SPR.N8.Tail56
