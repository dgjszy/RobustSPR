import SPR.N9.Trident.Loss
import SPR.N9.Trident.Necessary
import SPR.N9.Trident.Reading
import SPR.N8.QuarticCost.Omega

/-!
# The first reading pays for a late interpolating root
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Triple (Window)
open QuarticCost

namespace Physical

variable {B : Data} {I : Interp B} {P : Project I} {R : Coordinates P} {W : Window}
  (U : Link R W)

include U

open Quote

theorem fundO (A : Upper B) (h : 2 * W.J ≤ W.O) :
    e B * (B.l - I.Ω) ≤ W.b * Quote.scale W * B.v := by
  have ht : 2 * (B.j - B.v) ≤ I.Ω - B.v := by
    linarith only [U.j,U.o,mul_le_mul_of_nonneg_right h B.vpos.le]
  have he := costO R A ht
  rw [product U,← U.o,← ho U] at he
  have hv := B.vpos
  have hw := add_pos zero_lt_one W.po
  rw [← ho U]
  unfold Quote.scale
  field_simp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
  linarith only [he]

theorem excludeO (A : Upper B) (hh : A.Λ < B.l) (Q : Quote W)
    (h : 2 * W.J ≤ W.O) : False := by
  have h₁ : W.O < W.H := sub_pos.mp (lp W)
  have hr := (ratio U A hh U.o h₁).2
  have hi : (W.Z - W.H) / (W.Z - W.O) = w W / (1 + w W) := by
    change (W.Z - W.H) / W.v = _
    rw [wv,div_mul_eq_div_div]
    rfl
  rw [hi] at hr
  have hf := hr.trans (mul_le_mul_of_nonneg_right (fundO U A h)
    (div_pos Q.wp (add_pos zero_lt_one Q.wp)).le)
  have hn := U.necessary A (d := Q.r - W.R) (w := charge W)
    (by
      unfold charge
      rw [show W.b * Quote.scale W * w W / (1 + w W) * B.v =
        W.b * Quote.scale W * B.v * (w W / (1 + w W)) by ring]
      exact hf.trans (le_add_of_nonneg_left
        (mul_nonneg (mul_pos (mul_pos B.gp I.wp) I.zp).le (sub_nonneg.mpr Q.lo))))
    (by linarith only [Q.rp]) (by linarith only [Q.hi])
  rw [show W.R + (Q.r - W.R) = Q.r by ring] at hn
  exact ((Q.firstBranch.trans_le (weaken Q.hi.le))).asymm hn

end Physical

end
end SPR.N9.Trident

