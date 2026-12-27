import SPR.N9.Trident.Span

/-!
# The lower readings pay for the pole and the top two coefficients
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


variable {B : Data} (I : Interp B)

open Spaced


theorem pole : I.ζ * I.ρ < B.y - B.v := by
  rcases le_total B.u (B.y - B.v) with h|h
  · exact ((mul_le_of_le_one_left I.rp.le I.z1).trans_lt (small I)).trans_le h
  have ha := sub_pos.mpr B.vy
  have hh := I.charge
  unfold Interp.fee at hh
  apply lt_of_mul_lt_mul_right _ (mul_pos I.po ha).le
  have ht : B.v - I.β < I.Ω := by linarith only [I.bp,I.vo]
  have he := mul_le_mul_of_nonneg_left h I.fee_pos.le
  unfold Interp.fee at he
  linarith only [hh,he,
    mul_lt_mul_of_pos_left ht (sq_pos_of_pos ha),
    mul_lt_mul_of_pos_left B.xy (mul_pos ha (sub_pos.mpr I.bv))]


theorem diff : (I.ζ * I.ρ - (B.u - I.β)) * B.v ≤ (B.y - B.v) ^ 2 := by
  have h := firstCost I
  unfold Interp.fee at h
  have hh : I.ζ * I.ρ * B.v ≤ (B.u - I.β) * (B.x - B.u) := by
    apply le_of_mul_le_mul_right _ I.po
    linarith only [h,mul_lt_mul_of_pos_left (show B.y - B.u < I.Ω by
      linarith only [I.yo,B.upos]) (mul_pos (sub_pos.mpr I.bu)
        (sub_pos.mpr (B.uv.trans B.vx)))]
  linarith only [hh,mul_lt_mul_of_pos_left B.xy (sub_pos.mpr I.bu),
    mul_pos (sub_pos.mpr I.bu) I.bp,sq_nonneg (B.y - B.v - (B.u - I.β)),
    sq_nonneg (B.y - B.v),sq_nonneg (B.u - I.β)]

end
end SPR.N9.Trident

