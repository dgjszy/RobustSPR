import SPR.N9.Trident.Product

/-!
# Factoring out the exact pole ratio
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates
open SPR.N8.Triple (Envelope above below)

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

def C₀ := (R.k - I.Ω) * (R.n - I.Ω) / ((I.Ω - B.v) * (I.Ω - B.u))
def factors := mid (B := B) I.β * R.front * mid (B := B) R.g

theorem c₀ : 0 ≤ C₀ R :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr R.ok) (sub_nonneg.mpr (R.ok.trans R.kn.le)))
    (mul_pos (sub_pos.mpr I.vo) (sub_pos.mpr (B.uv.trans I.vo))).le

theorem quotient :
    charged I * factors R = ((R.k - B.u) * (R.n - B.u) / (I.Ω - B.u)) / R.Y := by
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
        (I.gain B.v * (B.v - B.τ) ^ 2 * B.L.val B.v /
          ((B.v - I.β) * (B.v - R.f) * (B.v - R.g))) := by
      unfold factors charged ell mid front
      field_simp
    _ = _ := by
      rw [R.normalize,mul_div_cancel_left₀ _ (by positivity)]
      have hh := sub_pos.mpr (B.uv.trans I.vo)
      congr 1
      field_simp
      linarith only [R.firstNode]

theorem exactRate :
    R.Y * (charged I * factors R - 1) = (B.v - B.u) * (1 - C₀ R) := by
  rw [quotient,mul_sub,mul_div_cancel₀ _ R.yPos.ne']
  have ho := sub_pos.mpr I.vo
  have hv := sub_pos.mpr (B.uv.trans I.vo)
  unfold C₀
  field_simp
  linarith only [congrArg (fun a : ℝ => a * (I.Ω - B.u)) R.yEq]

end
end SPR.N9.Trident

