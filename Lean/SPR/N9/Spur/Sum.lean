import SPR.N9.Spur.Debit
import SPR.N8.Tail56.Expansion

/-!
# Three growth ratios, with the smaller loss at the new origin
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

open SPR.N8.Tail56 (rate step expand)
private theorem combine {v u D E Y x : ℝ} (hu : 0 < u) (hv : u < v) (hy : 0 < Y)
    (hd : 1 - (v - u) * D ≤ E) (he : u / v ≤ E) (hx : 3 ≤ x)
    (h : E * (1 + (v - u) / u * (x - 3)) ≤ (Y + (v - u)) / Y) : x ≤ 3 + v / Y + v * D := by
  have hp := hu.trans hv
  have ht := mul_le_mul_of_nonneg_right he (mul_nonneg
    (div_pos (sub_pos.mpr hv) hu).le (sub_nonneg.mpr hx))
  have hh : 1 - (v - u) * D + u / v * ((v - u) / u * (x - 3)) ≤ (Y + (v - u)) / Y := by
    linarith only [hd,ht,h]
  field_simp at hh ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
  linarith only [hh]

theorem sumCap (hs : B.L.m * B.v ≤ B.L.p) :
    rate B.τ I.β B.v + rate 0 R.f B.v + rate B.τ R.g B.v ≤ 3 + B.v / R.Y + B.v * debit I := by
  obtain ⟨ha,h₁⟩ := step B.τp.le I.tb I.bu B.uv
  obtain ⟨hb,h₂⟩ := step le_rfl R.pf R.fu B.uv
  obtain ⟨hc,h₃⟩ := step B.τp.le R.tg R.gu B.uv
  rw [sub_zero,sub_zero,mul_comm B.u (B.v - R.f),mul_comm B.v (B.u - R.f)] at h₂
  have he := expand ha hb hc (div_pos (sub_pos.mpr B.uv) B.upos) h₁ h₂ h₃
  apply combine B.upos B.uv R.yPos (bottom R hs) (base R hs) (by linarith)
  have hh := (div_pos B.upos B.vpos).trans_le (base R hs)
  have hf := (mul_le_mul_of_nonneg_left he hh.le)
  apply hf.trans
  rw [← mul_assoc,← mul_assoc]
  exact R.ratio'

theorem budget :
    debit I * R.Y ≤ rate B.τ I.β B.v * rate 0 R.f B.v * rate B.τ R.g B.v := by
  have h₁ := sub_pos.mpr I.bv
  have h₂ := sub_pos.mpr R.fv
  have h₃ := sub_pos.mpr R.gv
  have h₄ := B.vpos
  have h₅ := R.Lpos
  have h₆ := sub_pos.mpr B.τv
  have h₇ := R.yPos
  rw [← le_div_iff₀ h₇]
  unfold debit rate
  simp only [sub_zero]
  refine max_le (by positivity) ?_
  have hq : (B.v ^ 2 - B.L.p) * I.ζ ≤ B.v ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left I.z1 (sq_nonneg B.v),mul_pos B.L.pp I.zp]
  have ht := I.rp
  have hz := R.normalize
  rw [Interp.gain] at hz
  field_simp at hz ⊢
  apply le_of_mul_le_mul_left _ I.zp
  linarith only [congrArg (fun t => B.v * t) hz,
    mul_le_mul_of_nonneg_right hq (show 0 ≤
      (B.v - I.β) * (B.v - R.f) * (B.v - R.g) * R.Y by positivity)]


end Coordinates
end
end SPR.N9.Spur

