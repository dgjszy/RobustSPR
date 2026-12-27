import SPR.N8.Reverse567.Terminal

/-!
# Two positive residues for the same physical chord
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def leftPole (B : Frame) (w : ℝ) :=
  (B.l - w) * (B.h - B.d) * (B.j - B.h) / ((B.d - w) * (B.j - w) * (B.l - B.h))

def rightPole (B : Frame) (w : ℝ) :=
  (B.h - w) * (B.l - B.d) * (B.l - B.j) / ((B.d - w) * (B.j - w) * (B.l - B.h))

/-- Physical two-pole form, prior to multiplication by Y−w. -/
def M (B : Frame) (w t : ℝ) := B.leftPole w/(B.h-t)+B.rightPole w/(B.l-t)

def sec (B : Frame) (w : ℝ) :=
  B.leftPole w / ((B.h - B.p) * (B.h - B.q)) + B.rightPole w / ((B.l - B.p) * (B.l - B.q))

def valueAt (B : Frame) (w n : ℝ) := B.M w B.p - ((B.p-n)*B.q/n)*B.sec w

theorem hp' (B : Frame) : B.h < B.p := B.hj.trans B.jp
theorem pl (B : Frame) : B.p < B.l := B.pq.trans B.ql
theorem np' (B : Frame) : B.n < B.p := B.ny.trans (B.yj.trans B.jp)

variable {w t : ℝ} (P : B.Pivot w)

theorem Pivot.left (P : B.Pivot w) : 0 < B.leftPole w :=
  div_pos (mul_pos (mul_pos (sub_pos.mpr (P.bounds.2.trans_lt B.ul))
    (sub_pos.mpr B.dh)) (sub_pos.mpr B.hj))
    (mul_pos (mul_pos (sub_pos.mpr (P.bounds.2.trans_lt B.ud))
      (sub_pos.mpr (P.bounds.2.trans_lt B.uj))) (sub_pos.mpr B.hl))

theorem Pivot.right (P : B.Pivot w) : 0 < B.rightPole w :=
  div_pos (mul_pos (mul_pos (sub_pos.mpr (P.bounds.2.trans_lt B.uh))
    (sub_pos.mpr (B.dh.trans B.hl))) (sub_pos.mpr B.jl))
    (mul_pos (mul_pos (sub_pos.mpr (P.bounds.2.trans_lt B.ud))
      (sub_pos.mpr (P.bounds.2.trans_lt B.uj))) (sub_pos.mpr B.hl))

theorem Pivot.sec (P : B.Pivot w) : 0 < B.sec w :=
  add_pos (div_pos P.left (mul_pos_of_neg_of_neg (sub_neg.mpr B.hp')
    (sub_neg.mpr (B.hp'.trans B.pq)))) (div_pos P.right
    (mul_pos (sub_pos.mpr B.pl) (sub_pos.mpr B.ql)))

theorem secEq (B : Frame) (w : ℝ) :
    B.M w B.q - B.M w B.p = (B.q - B.p) * B.sec w := by
  have hp := (sub_neg.mpr B.hp').ne
  have hq := (sub_neg.mpr (B.hp'.trans B.pq)).ne
  have hl := sub_pos.mpr B.pl
  have hl' := sub_pos.mpr B.ql
  unfold M sec
  field_simp
  ring

include P

theorem Pivot.identity (hh : B.h ≠ t) (hl : t < B.l) :
    B.line w t = 1 - (t - w) * B.M w t := by
  have ht := sub_ne_zero.mpr hh
  have hl' := sub_pos.mpr hl
  have hd := sub_pos.mpr (P.bounds.2.trans_lt B.ud)
  have hj := sub_pos.mpr (P.bounds.2.trans_lt B.uj)
  have he := sub_pos.mpr B.hl
  unfold line M leftPole rightPole
  field_simp
  ring

theorem Pivot.adjust (hw : w < t) (hh : B.h < t) (hg : B.γ < t) (hl : t < B.l) :
    B.adjusted w t - w * (1 / (t - w)) =
      1 + t / (t - B.γ) * ((B.γ - w) * B.M w t - 1) := by
  have h₁ := sub_pos.mpr hw
  have h₂ := sub_pos.mpr hg
  rw [adjusted,ordinate,P.identity hh.ne hl]
  field_simp
  ring

include H

theorem Data.intercept (hc : B.Curved) : 1 / (B.γ - w) < B.valueAt w B.γ := by
  have he : B.adjusted w B.q-w*(1/(B.q-w)) < B.adjusted w B.p-w*(1/(B.p-w)) := by
    have hy := H.fall P hc
    unfold diff at hy
    linarith only [hy]
  have hp := sub_pos.mpr B.γp'
  have hq := sub_pos.mpr (B.γp'.trans B.pq)
  have hg := sub_pos.mpr (P.wi.trans B.iγ)
  have ha := B.γp
  have hd := sub_pos.mpr B.pq
  rw [P.adjust (wq P) (B.hp'.trans B.pq) (B.γp'.trans B.pq) B.ql,
    P.adjust (wp P) B.hp' B.γp' B.pl,
    show B.M w B.q = B.M w B.p+(B.q-B.p)*B.sec w by linarith only [B.secEq w]] at he
  unfold valueAt
  field_simp at he ⊢
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [he]

theorem Data.atN (hc : B.Curved) : 1 / (B.γ - w) < B.valueAt w B.n := by
  have hg := B.γp
  have hn := B.np
  have hr : (B.p-B.n)*B.q/B.n < (B.p-B.γ)*B.q/B.γ := by
    rw [div_lt_div_iff₀ hn hg]
    linarith only [mul_pos (mul_pos B.pp B.qp) (sub_pos.mpr B.γn)]
  exact (H.intercept P hc).trans (sub_lt_sub_left (mul_lt_mul_of_pos_right hr P.sec) _)

end Frame

end
end SPR.N8.Reverse567
