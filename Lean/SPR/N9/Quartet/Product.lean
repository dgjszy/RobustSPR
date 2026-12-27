import SPR.N9.Quartet.Transfer
import SPR.N9.Quartet.Front

/-!
# Combining four factors at three actual nodes
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Roots

variable {L : Frame} {I : Plot L} {P : Bridge I} (R : Roots P)


theorem fu : R.f < L.u := R.ft.trans L.τu
theorem gu : R.g < L.u := R.gb.trans I.βu
theorem va : L.v < R.a := L.vj.trans R.ja
theorem pb : L.p < R.b := L.pl.trans R.lb

def F (t : ℝ) :=
  Chord.front L.τ I.β t * Chord.front L.τ R.g t * Chord.front (-I.g) R.f t *
    Chord.endPair L.w I.W t

def loss := I.g₀ + (R.g - L.τ) / ((L.v - L.τ) * (L.u - R.g)) +
  (R.f - -I.g) / ((L.v - -I.g) * (L.u - R.f)) + (2 / (L.w - L.v) - 1 / (I.W - L.v))

theorem chord : Chord L.u L.v L.p R.loss R.F :=
  (((Chord.early I.τβ I.βu L.uv L.vp).mul (Chord.early R.tg R.gu L.uv L.vp) L.uv).mul
    (Chord.early ((neg_neg_of_pos I.gp).trans R.fp) R.fu L.uv L.vp) L.uv).mul
    (Chord.late L.uv L.vp L.pw I.wW) L.uv

theorem bare :
    I.g₀ + I.g / (L.v * (L.v + I.g)) + (2 / (L.w - L.v) - 1 / (I.W - L.v)) < R.loss := by
  have hg := (Chord.early R.tg R.gu L.uv L.vp).cost
  have hv := L.vpos
  have ht := add_pos hv I.gp
  have h : I.g / (L.v * (L.v + I.g)) < (R.f + I.g) / ((L.v + I.g) * (L.u - R.f)) := by
    rw [mul_comm L.v]
    exact (div_lt_div_of_pos_left I.gp (mul_pos ht (sub_pos.mpr R.fu))
      (mul_lt_mul_of_pos_left ((sub_lt_self L.u R.fp).trans L.uv) ht)).trans
        (div_lt_div_of_pos_right (lt_add_of_pos_left _ R.fp) (mul_pos ht (sub_pos.mpr R.fu)))
  unfold loss
  rw [sub_neg_eq_add,sub_neg_eq_add]
  linarith only [hg,h]

theorem higher : I.g₀ + 1 / (I.W - L.v) < R.loss := by
  have h := one_div_lt_one_div_of_lt (sub_pos.mpr (L.vp.trans L.pw))
    (sub_lt_sub_right I.wW L.v)
  linarith only [R.bare,h,div_pos I.gp (mul_pos L.vpos (add_pos L.vpos I.gp)),
    show (2:ℝ) / (L.w - L.v) = 2 * (1 / (L.w - L.v)) by ring]

end Roots

end
end SPR.N9.Quartet

