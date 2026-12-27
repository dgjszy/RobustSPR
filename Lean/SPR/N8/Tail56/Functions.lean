import SPR.N8.Tail56.Linear
import SPR.N8.Tail56.Mean
import SPR.N8.Five.Extra

/-!
# Two divisors for the same physical terminal contacts
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

def meter (b : Bool) : Meter :=
  ⟨B.m,B.p,B.x,I.Ω,mean B.D B.p,b,B.xpos,B.xm,B.mp,B.xy.trans I.yo,I.op,
   (by linarith only [mean_nn B.dw B.dd B.ppos]),mean_le B.dw B.dd B.ppos⟩

def shift (b : Bool) (t : ℝ) := if b then t else 1

def divs (B : Data) (b : Bool) (t : ℝ) := (t-B.r)*(t-B.s)*t^3*shift b t

def test (B : Data) (b : Bool) (t : ℝ) :=
  B.δ * (t - B.h) * (B.l - t) * B.E.eval t / (t ^ 3 * shift b t)

def residual (B : Data) (b : Bool) (t : ℝ) := pairDiv B.L t/shift b t

def G (b : Bool) (t : ℝ) :=
  residual B b t * frac 0 B.τ t ^ 2 * I.M t

def J (b : Bool) (C : ℝ → ℝ) (t : ℝ) :=
  (I.ω⁻¹ * (C t / t ^ 3) * I.M t) * (B.D.eval t / shift b t)

theorem divPos {b : Bool} {t : ℝ} (ht : B.y < t) : 0 < divs B b t := by
  have hi := B.vy.trans ht
  have hm := B.ypos.trans ht
  have h₁ := sub_pos.mpr (B.sv.trans hi)
  have h₂ := sub_pos.mpr (B.ra.trans (B.av.trans hi))
  unfold divs shift
  split <;> positivity

theorem testEq (B : Data) (b : Bool) (t : ℝ) (ht : B.y < t) :
    divs B b t * test B b t = -(B.δ * B.X t * B.E.eval t) := by
  have hm := B.ypos.trans ht
  have he : 0 < shift b t := by unfold shift; split <;> positivity
  unfold divs test Layout.X
  field_simp
  ring

end
end SPR.N8.Tail56
