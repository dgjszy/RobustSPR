import SPR.N8.Triple.Rate
import SPR.N8.Triple.Nine

/-!
# Returning the two simultaneous bounds to the physical coordinates
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle Tail56

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

def envelope (hm : B.L.m < 0) : Envelope := by
  have hv := B.vpos
  refine ⟨(2*B.v-2*B.L.m)/B.v,B.L.val B.v/B.v^2,R.Y/B.v,I.ζ,g R,C₀ R,
    ?_,?_,I.zp,I.z1,gp R,c₀ R,?_,?_,?_,?_⟩
  · field_simp
    linarith only [hm]
  · field_simp
    unfold Twin.Pair.val Twin.quad
    linarith only [B.L.pp]
  · field_simp
    linarith only [ys R]
  · field_simp
    linarith only [linear R]
  · field_simp
    linarith only [mean R]
  · field_simp
    have hh := rate R hm
    unfold Twin.Pair.val Twin.quad at hh ⊢
    linarith only [hh]

theorem distance (hm : B.L.m < 0) :
    R.Y < I.ζ * (2 * B.v - 2 * B.L.m) + 65 / 64 * B.v := by
  have hh := (envelope R hm).sharp
  dsimp only [envelope] at hh
  have hv := B.vpos
  field_simp at hh
  linarith only [hh]

theorem excess (hm : B.L.m < 0) :
    (R.k - I.Ω) * (R.n - I.Ω) ≤ (1 + I.ζ) * (I.Ω - B.v) * I.Ω := by
  have hh : C₀ R ≤ 1+I.ζ := (envelope R hm).product
  rw [C₀,div_le_iff₀ (mul_pos (sub_pos.mpr I.vo) (sub_pos.mpr (B.uv.trans I.vo)))] at hh
  linarith only [hh,mul_pos (mul_pos (add_pos zero_lt_one I.zp) (sub_pos.mpr I.vo)) B.upos]

end
end SPR.N8.Triple
