import SPR.N9.Trident.Rate
import SPR.N9.Trident.Cap
import SPR.N8.Triple.Nine

/-!
# A single rescaled envelope for all intercepts
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates
open SPR.N8.Triple (Envelope above below)

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)


theorem matching (I : Interp B) : I.gain B.v * B.L.val B.v = I.ζ * scale I := by
  rw [scale,Interp.gain]
  ring

theorem hold (I : Interp B) (hm : B.L.m < 0) :
    B.L.p * B.v ≤ (scale I - B.v * (level I - B.v)) * B.v := by
  have hv := B.vpos
  unfold scale level Twin.Pair.val Twin.quad
  field_simp
  linarith only [mul_pos I.rp B.L.pp,mul_pos (mul_pos I.rp hv) (neg_pos.mpr hm)]

def envelope (hm : B.L.m < 0) : Envelope := by
  have hv := B.vpos
  refine ⟨level I / B.v,scale I / B.v ^ 2,R.Y / B.v,I.ζ,g R,C₀ R,
    ?_,?_,I.zp,I.z1,gp R,c₀ R,?_,?_,?_,?_⟩
  · unfold level
    field_simp
    linarith only [hm,I.rp]
  · field_simp
    apply lt_of_mul_lt_mul_right _ hv.le
    linarith only [hold I hm,mul_pos B.L.pp hv]
  · have h := ys R
    rw [matching] at h
    field_simp
    linarith only [h]
  · have h := linear R
    rw [matching] at h
    field_simp
    linarith only [h]
  · have h := mean R
    rw [matching] at h
    field_simp
    linarith only [h]
  · field_simp
    linarith only [rate R hm]

theorem distance (hm : B.L.m < 0) :
    R.Y < I.ζ * (2 * B.v - 2 * B.L.m) + 65 / 64 * B.v + (B.y - B.v) := by
  have hh := (envelope R hm).sharp
  dsimp only [envelope,level] at hh
  have hv := B.vpos
  field_simp at hh
  linarith only [hh,pole I]

end
end SPR.N9.Trident

