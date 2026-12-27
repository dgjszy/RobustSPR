import SPR.N9.Trident.Envelope

/-!
# Two complementary product bounds
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem excess (hm : B.L.m < 0) :
    (R.k - I.Ω) * (R.n - I.Ω) ≤ (1 + I.ζ) * (I.Ω - B.v) * I.Ω := by
  have hh : C₀ R ≤ 1 + I.ζ := (envelope R hm).product
  rw [C₀,div_le_iff₀ (mul_pos (sub_pos.mpr I.vo) (sub_pos.mpr (B.uv.trans I.vo)))] at hh
  linarith only [hh,mul_pos (mul_pos (add_pos zero_lt_one I.zp) (sub_pos.mpr I.vo)) B.upos]

theorem largeExcess (hm : B.L.m < 0) (h : B.y ^ 2 ≤ B.L.p) :
    (R.k - I.Ω) * (R.n - I.Ω) ≤ (I.Ω - B.v) * I.Ω := by
  have he : level I / B.v ≤ scale I / B.v ^ 2 := by
    have hv := B.vpos
    field_simp
    apply le_of_mul_le_mul_right _ hv
    linarith only [hold I hm,mul_le_mul_of_nonneg_right h hv.le,
      mul_pos (mul_pos (sub_pos.mpr B.vy) (add_pos B.ypos B.vpos)) hv]
  have hh : C₀ R ≤ 1 := ((envelope R hm).large he).2
  rw [C₀,div_le_iff₀ (mul_pos (sub_pos.mpr I.vo) (sub_pos.mpr (B.uv.trans I.vo)))] at hh
  linarith only [hh,mul_pos (sub_pos.mpr I.vo) B.upos]

end
end SPR.N9.Trident

