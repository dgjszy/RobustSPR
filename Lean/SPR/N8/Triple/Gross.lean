import SPR.N8.Triple.Amplitude
import SPR.N8.Triple.Estimate
import SPR.N8.Triple.Upper

/-!
# Two coarse amplitude estimates in ordinary frequency units
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle Tail56

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem gross : B.γ * I.ω ≤ 3 * B.v - 2 * B.L.m + R.k + R.n - B.x - B.y := by
  linarith only [amplitude R,B.uv,R.ft,R.gv,B.τp]

theorem largeExcess (hm : B.L.m < 0) (h : B.y ^ 2 ≤ B.L.p) :
    (R.k - I.Ω) * (R.n - I.Ω) ≤ (I.Ω - B.v) * I.Ω := by
  have he : (2*B.v-2*B.L.m)/B.v ≤ B.L.val B.v/B.v^2 := by
    have hv := B.vpos
    field_simp
    unfold Twin.Pair.val Twin.quad
    linarith only [h,mul_pos (sub_pos.mpr B.vy) (add_pos B.ypos B.vpos)]
  have hh : C₀ R ≤ 1 := ((envelope R hm).large he).2
  rw [C₀,div_le_iff₀ (mul_pos (sub_pos.mpr I.vo) (sub_pos.mpr (B.uv.trans I.vo)))] at hh
  linarith only [hh,mul_pos (sub_pos.mpr I.vo) B.upos]

end
end SPR.N8.Triple
