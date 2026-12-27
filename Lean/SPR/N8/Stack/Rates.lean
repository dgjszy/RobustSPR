import SPR.N8.Stack.Model
import SPR.N8.Stack.Raise

/-!
# Reciprocal distances at the first fourth-cell contact
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

def X (_ : Model A) := A.x-A.d
def t (_ : Model A) := (A.y-A.x)/(A.x-A.d)
def h (_ : Model A) := (A.h-A.x)/(A.x-A.d)
def a (_ : Model A) := (A.x-A.d)/(A.x-A.v)
def b (_ : Model A) := (A.x-A.d)/(A.x-A.u)
def i (_ : Model A) := (A.x-A.d)/(A.x-A.i)
def e (_ : Model A) := (A.x-A.d)/A.x
def c (_ : Model A) := (A.x-A.d)/(A.x-A.c)
def α := B.X*B.L.rate A.x-B.c
def total := Secant.size B.a B.b B.α
def den := Secant.prod B.a B.b B.α B.t

theorem Xp : 0 < B.X := sub_pos.mpr A.dx
theorem tp : 0 < B.t := div_pos (sub_pos.mpr A.xy) B.Xp
theorem hp : 0 < B.h := div_pos (sub_pos.mpr (A.xy.trans A.yh)) B.Xp
theorem th : B.t < B.h := div_lt_div_of_pos_right (sub_lt_sub_right A.yh _) B.Xp
theorem ap : 0 < B.a := div_pos B.Xp (sub_pos.mpr A.vx)
theorem bp : 0 < B.b := div_pos B.Xp (sub_pos.mpr (A.uv.trans A.vx))
theorem ip : 0 < B.i := div_pos B.Xp (sub_pos.mpr (A.iv.trans A.vx))
theorem ep : 0 < B.e := div_pos B.Xp A.xp
theorem cp : 0 < B.c := div_pos B.Xp (sub_pos.mpr (A.ca.trans (A.ab.trans A.bx)))
theorem ba : B.b < B.a := div_lt_div_of_pos_left B.Xp (sub_pos.mpr A.vx)
  (sub_lt_sub_left A.uv A.x)
theorem ia : B.i < B.a := div_lt_div_of_pos_left B.Xp (sub_pos.mpr A.vx)
  (sub_lt_sub_left A.iv A.x)
theorem eb : B.e < B.b := div_lt_div_of_pos_left B.Xp (sub_pos.mpr (A.uv.trans A.vx))
  (sub_lt_self _ A.up)
theorem at' : B.a < 1 := (div_lt_one (sub_pos.mpr A.vx)).mpr (sub_lt_sub_left A.vd _)
theorem αp : 0 < B.α := by
  have he : B.c = B.X*(1/(A.x-A.c)) := by unfold c X; ring
  rw [α,he]
  exact sub_pos.mpr (mul_lt_mul_of_pos_left (B.rate_pos B.hm) B.Xp)
theorem early : B.α ≤ 2 * B.b := by
  have h := mul_le_mul_of_nonneg_left (B.rate_top B.hm) B.Xp.le
  have he := B.cp
  unfold α b
  unfold X at h ⊢
  have hv : (A.x-A.d)*(2/(A.x-A.u)) = 2*((A.x-A.d)/(A.x-A.u)) := by ring
  linarith only [h,he,hv]

theorem xt : B.X * B.t = A.y - A.x := mul_div_cancel₀ _ B.Xp.ne'
theorem xh' : B.X * B.h = A.h - A.x := mul_div_cancel₀ _ B.Xp.ne'
theorem xf : A.x * B.e = B.X := mul_div_cancel₀ _ A.xp.ne'

theorem dp : 0 < B.den := by
  have h₁ := B.ap
  have h₂ := B.bp
  have h₃ := B.αp
  have h₄ := B.tp
  unfold den Secant.prod
  positivity

end Model

end
end SPR.N8.Stack
