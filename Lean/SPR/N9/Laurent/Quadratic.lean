import SPR.N9.Laurent.Frame

/-!
# The translated constant and product bounds
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


theorem qnn : 0 ≤ F.q := by
  have hs := F.B.extended (-F.I.ρ) (neg_le_neg F.I.re.le)
  have hx := sq_pos_of_ne_zero (show F.B.V (-F.I.ρ) ≠ 0 from
    (mul_pos_of_neg_of_neg (sub_neg.mpr ((neg_neg_of_pos F.I.rp).trans F.B.xpos))
      (sub_neg.mpr ((neg_neg_of_pos F.I.rp).trans F.B.ypos))).ne')
  have ht := sq_pos_of_ne_zero (sub_neg.mpr ((neg_neg_of_pos F.I.rp).trans F.B.τp)).ne
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hs hx) ht

theorem center : 2 * F.B.L.m < F.B.y + F.I.Ω := by
  rcases le_or_gt F.B.L.m 0 with h|h
  · linarith only [h,F.B.ypos,F.I.po]
  have hh := (F.B.L.bound h.le).trans_lt F.R.radius
  nlinarith only [hh,sq_nonneg (F.B.y - F.I.Ω),add_pos F.B.ypos F.I.po,h]

theorem radius : F.q < F.A.y * F.o := by
  change F.B.L.val (-F.I.ρ) < (F.B.y + F.I.ρ) * (F.I.Ω + F.I.ρ)
  unfold Pair.val quad
  linarith only [F.R.radius,mul_lt_mul_of_pos_right F.center F.I.rp]

theorem upper : F.q < F.A.m * F.A.p :=
  F.radius.trans (mul_lt_mul_of_pos_right F.A.ym F.op' |>.trans
    (mul_lt_mul_of_pos_left F.op F.A.pm'))

theorem lm : 0 < F.B.L.val F.B.m := by
  have h := pos_of_mul_pos_right (F.B.lower_pos F.B.hm F.B.ml)
    (sq_nonneg (F.B.V F.B.m))
  exact pos_of_mul_pos_right h (sq_nonneg (F.B.m - F.B.τ))

theorem pos : 0 < F.L F.A.m := by
  rw [Leq,show F.A.m - F.I.ρ = F.B.m from add_sub_cancel_right _ _]
  exact F.lm

def Slow := F.B.L.m * F.B.v ≤ F.B.L.p

theorem quick (hs : ¬ F.Slow) :
    0 < F.B.L.m ∧ F.B.L.m < F.B.v ∧ F.q < F.M * F.A.m := by
  have ht := lt_of_not_ge hs
  have hp := pos_of_mul_pos_left (F.B.L.pp.trans ht) F.B.vpos.le
  have hv : F.B.L.m < F.B.v := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [F.B.L.bound hp.le,ht]
  refine ⟨hp,hv,?_⟩
  change F.B.L.val (-F.I.ρ) < (F.B.L.m + F.I.ρ) * (F.B.m + F.I.ρ)
  unfold Pair.val quad
  linarith only [ht,mul_lt_mul_of_pos_left F.B.vm hp,
    mul_lt_mul_of_pos_right (hv.trans F.B.vm) F.I.rp]

end Frame

end
end SPR.N9.Laurent

