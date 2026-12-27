import SPR.N8.Reverse567.Combined

/-!
# Eliminating J with two affine lower bounds

In the short strip we use x−1 as the nonnegative variable. This avoids
a derivative estimate for the rational expression in J.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Front

variable {A : Front} (H : A.Valid)

def w (A : Front) := A.P / A.C
def x (A : Front) := A.L + A.J

theorem wp (A : Front) : 0 < A.w := div_pos A.pp A.cp

theorem w1 (A : Front) : A.w < 1 := by
  rw [w,div_lt_one A.cp]
  linarith only [A.cr,A.rp]

theorem cw (A : Front) : A.C * A.w = A.P := mul_div_cancel₀ _ A.cp.ne'

theorem factorQ (A : Front) : A.Q * (1 - A.w) = 1 + A.C * (1 - A.w) := by
  have h : A.C*(1-A.w) = A.R := by linarith only [A.cw,A.cr]
  apply mul_left_cancel₀ A.cp.ne'
  rw [h,mul_left_comm A.C A.Q,h]
  linarith only [A.qr']

theorem xr (A : Front) : A.x = A.L + A.J := rfl

include H

theorem Valid.shortZ : A.Q * A.T < A.B * (1 - A.μ) * (A.B + 1) := by
  have hf : A.f < A.J := by
    linarith only [A.cap,mul_lt_mul_of_pos_left H.one A.fpos]
  have h₁ : A.T*A.V ≤ (A.K-A.f)*(A.B+1) := by
    rw [A.vr,A.kr,A.bc]
    linarith only [mul_pos (sub_pos.mpr hf) (add_pos A.cp zero_lt_one),
      mul_pos A.tp (sub_pos.mpr A.f1)]
  apply lt_of_mul_lt_mul_right _ A.vp.le
  linarith only [mul_lt_mul_of_pos_right H.zGain (add_pos A.bp zero_lt_one),
    mul_le_mul_of_nonneg_left h₁ A.Qp.le]

theorem Valid.lStrip : A.L * A.K * (A.x + 1) ≤ (A.K * A.x - A.J) * A.S := by
  have he : 1+A.L < A.K := by linarith only [A.kr,A.te,A.er,H.jc,A.cr,A.rp]
  rw [A.sr,A.xr]
  linarith only [mul_lt_mul_of_pos_right he A.jp]

theorem Valid.tStrip (ht : A.t ≤ 1) :
    A.T * A.K * (A.x + 1) ≤ 4 * (A.K * A.x - A.J) := by
  have hh : A.T ≤ 2 := by linarith only [A.tt,ht]
  rcases le_total 1 A.L with hl|hl
  · have h₁ : A.T*A.S ≤ 4*A.L := by
      linarith only [mul_le_mul_of_nonneg_right hh A.sp.le,A.sr,hl]
    apply le_of_mul_le_mul_right _ A.sp
    have hx : 0 < A.x := add_pos A.lp A.jp
    linarith only [H.lStrip,mul_le_mul_of_nonneg_right h₁
      (mul_pos A.kp (add_pos hx zero_lt_one)).le]
  · have h₂ : A.x-1 ≤ A.J := by linarith only [A.xr,hl]
    have h₃ : A.K = 1+A.x-A.P := by linarith only [A.kr,A.te,A.er,A.xr]
    have he : 0 < A.x-1 := sub_pos.mpr H.one
    have h₄ : 0 ≤ 4*A.J*(A.x-1)-A.T*(A.x-1)^2 := by
      linarith only [mul_le_mul_of_nonneg_right h₂ he.le,
        mul_le_mul_of_nonneg_right hh (sq_nonneg (A.x-1)),sq_nonneg (A.x-1)]
    have hp := mul_pos (mul_pos A.tp A.pp) (add_pos (add_pos A.lp A.jp) zero_lt_one)
    change 0 < A.T*A.P*(A.x+1) at hp
    linarith only [h₄,hp,congrArg (fun m => A.T*m*(A.x+1)) h₃,
      congrArg (fun m => m*A.x) A.kr]

theorem Valid.rate {g : ℝ} (hg : 0 < g) (h : g * A.K * (A.x + 1) ≤ A.K * A.x - A.J) :
    4 * A.e * A.Q * g < A.B ^ 2 * A.μ * A.w := by
  have hx : 0 < A.x := add_pos A.lp A.jp
  have hc : A.f*A.x < A.J := A.cap
  have he : A.F*A.x < A.J := (mul_lt_mul_of_pos_right A.ff hx).trans hc
  have hr : g*A.K*(A.J+A.F) < A.J*(A.K-A.f) := by
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [mul_lt_mul_of_pos_left he (mul_pos hg A.kp),
      mul_le_mul_of_nonneg_left h A.jp.le,mul_lt_mul_of_pos_left hc A.jp]
  have hz : A.Q*(A.K-A.f) < A.B*(A.J+A.F) := by
    linarith only [H.zGain,mul_lt_mul_of_pos_left H.vGain A.bp,
      mul_pos (mul_pos A.bp A.cp) A.mp]
  have hb : A.Q*g*A.K < A.B*A.J := by
    apply lt_of_mul_lt_mul_right _ (add_pos A.jp A.fp).le
    linarith only [mul_lt_mul_of_pos_left hr A.Qp,mul_lt_mul_of_pos_left hz A.jp]
  apply lt_of_mul_lt_mul_right _ (mul_pos A.kp A.cp).le
  have hd := congrArg (fun t => A.B^2*A.μ*t*A.K) A.cw
  dsimp only at hd
  linarith only [hd,mul_lt_mul_of_pos_left H.weakA A.bp,
    mul_lt_mul_of_pos_left hb (mul_pos A.ep A.cp)]

end Front

end
end SPR.N8.Reverse567
