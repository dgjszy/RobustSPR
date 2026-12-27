import Mathlib.Tactic

/-!
# Dimensionless front variables at a strict gain reversal

Every length is in units of c−r. The true root displacement q=ρ−a is
retained until after the second row. The same μ occurs in all five bounds.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

/-- Positive distances and allocation, before either split at C=1. -/
structure Front where
  R : ℝ
  P : ℝ
  L : ℝ
  J : ℝ
  F : ℝ
  f : ℝ
  y : ℝ
  q : ℝ
  μ : ℝ
  rp : 0 < R
  pp : 0 < P
  pe : P < 1
  lp : 0 < L
  jp : 0 < J
  fp : 0 < F
  ff : F < f
  fl : F < L
  qp : 0 < q
  qy : q < y
  qe : q < 1-P
  yt : y < 1+L-P-f
  mp : 0 < μ
  mu : μ < 1
  cap : f*(L+J) < J

namespace Front

variable (A : Front)

def C := A.R + A.P
def S := 1 + A.L
def B := A.S + A.R
def T := A.S - A.P
def V := A.B + A.J
def K := A.T + A.J
def e := 1 - A.P
def t := A.L - A.P
def θ := A.P/A.R
def Q := A.C + 1 + A.θ

/-- The prefix inequalities and all three physical contacts. -/
structure Valid : Prop where
  sum : A.C < A.J + A.F
  first : A.B - A.F < A.μ * A.K
  second : A.F ≤ A.C → A.B < A.μ * (A.K + A.F)
  z : (1+A.R)*(A.C+A.y)*(A.K-A.f-A.y) < A.R*A.B*(1-A.μ)*A.V
  a : 4*A.C*A.e*A.y*(A.K-A.f-A.y) < A.B*A.μ*A.P*A.K*A.q
  b : 1 < A.L → A.B*A.L*(A.L-1) < 3*A.S*A.μ*A.t

theorem cp : 0 < A.C := add_pos A.rp A.pp
theorem sp : 0 < A.S := add_pos zero_lt_one A.lp
theorem bp : 0 < A.B := add_pos A.sp A.rp
theorem yp : 0 < A.y := A.qp.trans A.qy
theorem ep : 0 < A.e := sub_pos.mpr A.pe
theorem fpos : 0 < A.f := A.fp.trans A.ff
theorem tf : A.f < A.T := by
  unfold T S
  linarith only [A.yp,A.yt]
theorem tp : 0 < A.T := A.fpos.trans A.tf
theorem vp : 0 < A.V := add_pos A.bp A.jp
theorem kp : 0 < A.K := add_pos A.tp A.jp
theorem θp : 0 < A.θ := div_pos A.pp A.rp
theorem Qp : 0 < A.Q := add_pos (add_pos A.cp zero_lt_one) A.θp

theorem f1 : A.f < 1 := by
  apply lt_of_mul_lt_mul_right _ A.jp.le
  linarith only [A.cap,mul_pos A.fpos A.lp]

theorem F1 : A.F < 1 := A.ff.trans A.f1

theorem sr : A.S = 1 + A.L := rfl
theorem br : A.B = A.S + A.R := rfl
theorem cr : A.C = A.R + A.P := rfl
theorem er : A.e = 1 - A.P := rfl
theorem tr : A.t = A.L - A.P := rfl
theorem qr : A.Q = A.C + 1 + A.θ := rfl
theorem kr : A.K = A.T + A.J := rfl
theorem vr : A.V = A.B + A.J := rfl
theorem tt : A.T = 1 + A.t := by unfold T S t; ring
theorem te : A.T = A.e + A.L := by unfold T S e; ring
theorem bc : A.B = A.T + A.C := by unfold B T C; ring
theorem vk : A.V = A.K + A.C := by rw [A.vr,A.bc,A.kr]; ring
theorem θr : A.θ * A.R = A.P := div_mul_cancel₀ _ A.rp.ne'
theorem qr' : A.Q * A.R = (1 + A.R) * A.C := by
  rw [A.qr]
  linarith only [A.θr,A.cr]

theorem bF : 0 < A.B - A.F := by linarith only [A.fl,A.br,A.sr,A.rp]
theorem kf : 0 < A.K - A.f := by linarith only [A.tf,A.kr,A.jp]
theorem kb : A.J < A.K - A.f := by linarith only [A.tf,A.kr]

end Front

end
end SPR.N8.Reverse567
