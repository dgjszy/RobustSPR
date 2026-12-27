import SPR.N9.Trident.Exact
import SPR.N9.Trident.Shift

/-!
# The increment bound for the same physical three factors
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates
open SPR.N8.Triple (Envelope above below)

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
    R.Y * (scale I - B.v * level I) + R.Y * g R * scale I + C₀ R * B.v * scale I ≤
      B.v * scale I := by
  have hh := Spur.Coordinates.base R ((mul_neg_of_neg_of_pos hm B.vpos).le.trans B.L.pp.le)
  rw [div_le_iff₀ B.vpos] at hh
  have he : 0 ≤ factors R - 1 :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (sub_pos.mpr B.uv).le (gp R)).trans
      (increase R)) B.upos
  have hb := (increase R).trans (mul_le_mul_of_nonneg_right hh he)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr B.uv)
  linarith only [mul_le_mul_of_nonneg_left (shift R hm) R.yPos.le,
    mul_le_mul_of_nonneg_left hb (mul_pos R.yPos (scale_pos R)).le,
    congrArg (fun a : ℝ => a * B.v * scale I) (exactRate R)]

end
end SPR.N9.Trident

