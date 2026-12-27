import SPR.N8.Triple.Exact
import SPR.N8.Triple.Sum

/-!
# A lower bound for the four-factor increment
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle Tail56

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

private theorem three {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    (a - 1) + (b - 1) + (c - 1) ≤ a * b * c - 1 := by
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb),
    mul_pos (sub_pos.mpr (one_lt_mul_of_lt_of_le ha hb.le)) (sub_pos.mpr hc)]

theorem increase :
    (B.v - B.u) * g R ≤ B.u * (factors R - 1) := by
  have hh := three (middle I.tb I.bu) R.frontOne (middle R.tg R.gu)
  unfold factors g x z
  linarith only [mul_le_mul_of_nonneg_left hh B.upos.le,
    share I.tb I.bu, share R.tg R.gu, lead R]

theorem rate (hm : B.L.m < 0) :
    R.Y * (B.L.p - B.v ^ 2) + R.Y * g R * B.L.val B.v + C₀ R * B.v * B.L.val B.v ≤
      B.v * B.L.val B.v := by
  have hh := base R ((mul_neg_of_neg_of_pos hm B.vpos).le.trans B.L.pp.le)
  rw [div_le_iff₀ B.vpos] at hh
  have he : 0 ≤ factors R - 1 :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (sub_pos.mpr B.uv).le (gp R)).trans
      (increase R)) B.upos
  have ha : (B.v - B.u) * (B.L.p - B.v ^ 2) ≤ (ell (B := B) - 1) * B.v * B.L.val B.v := by
    have hl := R.Lpos
    have hu := B.upos
    unfold ell
    field_simp
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_nonneg B.L.pp.le (sq_nonneg (B.v - B.u))]
  have hb := (increase R).trans (mul_le_mul_of_nonneg_right hh he)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr B.uv)
  linarith only [mul_le_mul_of_nonneg_left ha R.yPos.le,
    mul_le_mul_of_nonneg_left hb (mul_pos R.yPos R.Lpos).le,
    congrArg (fun a : ℝ => a * B.v * B.L.val B.v) (exactRate R)]

end
end SPR.N8.Triple
