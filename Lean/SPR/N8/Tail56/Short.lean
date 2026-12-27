import SPR.N8.Tail56.Loss
import SPR.N8.Tail56.Expansion

/-!
# Bounding the sum of the three short ratios
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

private theorem combine {v u D E Y x : ℝ} (hu : 0 < u) (hv : u < v) (hy : 0 < Y)
    (hd : 1 - (v - u) * D ≤ E) (he : u / v ≤ E) (hx : 3 ≤ x)
    (h : E * (1 + (v - u) / u * (x - 3)) ≤ (Y + (v - u)) / Y) : x ≤ 3 + v / Y + v * D := by
  have hp := hu.trans hv
  have ht := mul_le_mul_of_nonneg_right he (mul_nonneg
    (div_pos (sub_pos.mpr hv) hu).le (sub_nonneg.mpr hx))
  have hh : 1-(v-u)*D+u/v*((v-u)/u*(x-3)) ≤ (Y+(v-u))/Y := by
    linarith only [hd,ht,h]
  field_simp at hh ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
  linarith only [hh]

theorem short (hs : B.L.m * B.v ≤ B.L.p) :
    rate B.τ I.β B.v + rate 0 R.f B.v + rate B.τ R.g B.v ≤ 3 + B.v / R.Y + B.v * deficit B := by
  obtain ⟨ha,h₁⟩ := step B.τp.le I.tb I.bu B.uv
  obtain ⟨hb,h₂⟩ := step le_rfl R.pf R.fu B.uv
  obtain ⟨hc,h₃⟩ := step B.τp.le R.tg R.gu B.uv
  rw [sub_zero,sub_zero,mul_comm B.u (B.v-R.f),mul_comm B.v (B.u-R.f)] at h₂
  have he := expand ha hb hc (div_pos (sub_pos.mpr B.uv) B.upos) h₁ h₂ h₃
  apply combine B.upos B.uv R.yPos (bottom R) (base R hs) (by linarith)
  have hh := (div_pos B.upos B.vpos).trans_le (base R hs)
  have hf := (mul_le_mul_of_nonneg_left he hh.le)
  apply hf.trans
  rw [← mul_assoc,← mul_assoc]
  exact R.ratio

end
end SPR.N8.Tail56
