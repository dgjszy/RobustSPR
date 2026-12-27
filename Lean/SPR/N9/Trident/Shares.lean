import SPR.N9.Spur.Single
import SPR.N8.Triple.Moment
import SPR.N8.Triple.Envelope

/-!
# Three factors at the second node
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates
open SPR.N8.Triple (Envelope above below)

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

def x (I : Interp B) := (I.β - B.τ) / (B.v - I.β)
def y := R.f / (B.v - R.f)
def z := (R.g - B.τ) / (B.v - R.g)
def g := x I + y R + z R

theorem xp (I : Interp B) : 0 < x I := div_pos (sub_pos.mpr I.tb) (sub_pos.mpr I.bv)
theorem yp : 0 < y R := div_pos R.pf (sub_pos.mpr R.fv)
theorem zp : 0 < z R := div_pos (sub_pos.mpr R.tg) (sub_pos.mpr R.gv)

theorem share {t : ℝ} (ht : B.τ < t) (hu : t < B.u) :
    (B.v - B.u) * ((t - B.τ) / (B.v - t)) ≤ B.u * (mid (B := B) t - 1) := by
  have h₁ := sub_pos.mpr (hu.trans B.uv)
  have h₂ := sub_pos.mpr B.τv
  have h₃ := sub_pos.mpr hu
  have h₄ := B.τp.trans ht
  unfold mid
  field_simp
  have he : 0 < B.u * (B.v - t) - (B.v - B.τ) * (B.u - t) := by
    linarith only [mul_pos h₄ (sub_pos.mpr B.uv),mul_pos B.τp h₃]
  linarith only [mul_pos (mul_pos (sub_pos.mpr B.uv) (sub_pos.mpr ht)) he]

theorem lead :
    (B.v - B.u) * y R ≤ B.u * (R.front - 1) := by
  have h₁ := sub_pos.mpr R.fv
  have h₂ := sub_pos.mpr R.fu
  have h₃ := B.vpos
  unfold y front
  field_simp
  linarith only [mul_nonneg (sq_nonneg (B.v - B.u)) (sq_nonneg R.f)]

end
end SPR.N9.Trident

