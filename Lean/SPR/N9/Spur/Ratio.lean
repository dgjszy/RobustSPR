import SPR.N9.Spur.Scale

/-!
# Paying for the new pole changes the early ratio only in the favourable direction
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)
namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

def ell := B.L.val B.u * B.v / (B.L.val B.v * B.u)
def mid (z : ℝ) := (B.u - B.τ) * (B.v - z) / ((B.v - B.τ) * (B.u - z))
def front := (B.v - R.f) * B.u / ((B.u - R.f) * B.v)

theorem firstBound :
    I.gain B.u * (B.u - B.τ) ^ 2 * B.L.val B.u ≤
      (B.u - I.β) * (B.u - R.f) * (B.u - R.g) * (R.Y + (B.v - B.u)) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (B.uv.trans I.vo))
  have ha := mul_pos (mul_pos (sub_pos.mpr I.bu) (sub_pos.mpr R.fu)) (sub_pos.mpr R.gu)
  linarith only [R.firstNode,mul_le_mul_of_nonneg_left R.atU ha.le]

theorem poleRatio :
    (I.gain B.u / I.gain B.v * ell (B := B)) * mid (B := B) I.β * R.front * mid (B := B) R.g ≤
      (R.Y + (B.v - B.u)) / R.Y := by
  have h₀ := B.upos
  have h₁ := B.vpos
  have h₂ := sub_pos.mpr B.τv
  have h₃ := sub_pos.mpr I.bu
  have h₄ := sub_pos.mpr R.fu
  have h₅ := sub_pos.mpr R.gu
  have h₆ := R.Lpos
  have h₇ := I.gain_pos B.vpos
  have h₈ := sub_pos.mpr I.bv
  have h₉ := sub_pos.mpr R.fv
  have h₁₀ := sub_pos.mpr R.gv
  calc
    _ = (I.gain B.u * (B.u - B.τ) ^ 2 * B.L.val B.u / ((B.u - I.β) * (B.u - R.f) * (B.u - R.g))) /
        (I.gain B.v * (B.v - B.τ) ^ 2 * B.L.val B.v / ((B.v - I.β) * (B.v - R.f) *
         (B.v - R.g))) := by
      unfold ell mid front
      field_simp
    _ ≤ _ := by
      rw [R.normalize,mul_div_cancel_left₀ _ (by positivity)]
      apply div_le_div_of_nonneg_right _ R.yPos.le
      rw [div_le_iff₀ (by positivity),mul_comm (R.Y+_)]
      exact R.firstBound

theorem ratio :
    ell (B := B) * mid (B := B) I.β * R.front * mid (B := B) R.g ≤
      (R.Y + (B.v - B.u)) / R.Y := by
  have ha : I.gain B.v ≤ I.gain B.u := by
    rw [Interp.gain,Interp.gain,div_le_div_iff₀ B.vpos B.upos]
    linarith only [mul_pos (mul_pos I.zp I.rp) (sub_pos.mpr B.uv)]
  have hh := (one_le_div (I.gain_pos B.vpos)).mpr ha
  have h₀ := B.upos
  have h₁ := B.vpos
  have h₂ := sub_pos.mpr B.τv
  have h₃ := sub_pos.mpr I.bu
  have h₄ := sub_pos.mpr R.fu
  have h₅ := sub_pos.mpr R.gu
  have h₆ := R.Lpos
  have h₇ := B.L.nn B.upos.le
  have h₈ := sub_pos.mpr I.bv
  have h₉ := sub_pos.mpr R.fv
  have h₁₀ := sub_pos.mpr R.gv
  have h₁₁ := sub_pos.mpr B.τu
  apply le_trans _ R.poleRatio
  simp only [mul_assoc]
  refine le_mul_of_one_le_left ?_ hh
  unfold ell mid front
  positivity

end Coordinates


end
end SPR.N9.Spur

