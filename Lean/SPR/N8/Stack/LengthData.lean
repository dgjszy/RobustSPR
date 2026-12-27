import SPR.N8.Stack.TwoRadii

/-!
# Lengths from the middle weak odd root
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

def F (_ : Model A) := A.d-A.u
def V (_ : Model A) := A.d-A.v
def I (_ : Model A) := A.d-A.i
def H (_ : Model A) := A.h-A.d
def K (_ : Model A) := A.k-A.d
def U (_ : Model A) := A.l-A.d
def W (_ : Model A) := A.n-A.d
def C (_ : Model A) := A.d-A.c
def J := B.top-A.d
def Λ := Real.sqrt (B.U*B.W)

theorem fp : 0 < B.F := sub_pos.mpr A.ud
theorem vp : 0 < B.V := sub_pos.mpr A.vd
theorem vi : B.V < B.I := sub_lt_sub_left A.iv _
theorem iF : B.I < B.F := sub_lt_sub_left A.ui _
theorem vf : B.V < B.F := B.vi.trans B.iF
theorem xk : B.X < B.K := sub_lt_sub_right A.xk _
theorem kh : B.K < B.H := sub_lt_sub_right (A.ky.trans A.yh) _
theorem xH : B.X < B.H := B.xk.trans B.kh
theorem Hp : 0 < B.H := B.Xp.trans B.xH
theorem hu : B.H < B.U := sub_lt_sub_right A.hl _
theorem hw' : B.H < B.W := sub_lt_sub_right (A.hN.trans A.Nn) _
theorem up : 0 < B.U := B.Hp.trans B.hu
theorem Wp : 0 < B.W := B.Hp.trans B.hw'
theorem lap : 0 < B.Λ := Real.sqrt_pos.mpr (mul_pos B.up B.Wp)
theorem sqla : B.Λ ^ 2 = B.U * B.W := Real.sq_sqrt (mul_pos B.up B.Wp).le
theorem Cp : 0 < B.C := sub_pos.mpr (A.ca.trans (A.ab.trans A.bd))
theorem hj' : B.H < B.J := sub_lt_sub_right (B.hl.trans_le B.lt') _
theorem jp : 0 < B.J := B.Hp.trans B.hj'
theorem rj : B.rad ≤ B.J := le_sub_iff_add_le'.mpr B.rt

theorem sep : B.H * B.X < B.F * B.V := by
  have hf := mul_pos B.fp B.vp
  have hh := (genuine A).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_right A.Nl A.d) hf.le)
  exact (mul_lt_mul_of_pos_left B.xk B.Hp).trans
    (lt_of_mul_lt_mul_right hh B.up.le)

theorem Hx : B.H = B.X * (1 + B.h) := by
  rw [mul_add,mul_one,B.xh']
  unfold X H
  ring

theorem ae : B.a = B.X / (B.X + B.V) := by
  unfold a X V
  ring_nf

theorem be : B.b = B.X / (B.X + B.F) := by
  unfold b X F
  ring_nf

theorem ie : B.i = B.X / (B.X + B.I) := by
  unfold i X I
  ring_nf

theorem ab : B.b ≤ 1 - B.a := by
  rw [B.ae,B.be]
  have hx := B.Xp
  have hu := B.fp
  have hv := B.vp
  field_simp
  linarith only [B.sep,mul_lt_mul_of_pos_right B.xH hx]

theorem αt : B.α < 1 := by linarith only [B.early,B.ab,B.ba]

end Model

end
end SPR.N8.Stack
