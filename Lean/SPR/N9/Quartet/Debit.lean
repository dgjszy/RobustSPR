import SPR.N9.Quartet.Third

/-!
# The exact deficit is paid by the third and fourth ordinary coefficients
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


theorem defect_pos : 0 < I.defect := by
  obtain ⟨P⟩ := I.bridge
  obtain ⟨K⟩ := P.remainder
  obtain ⟨F⟩ := K.shape
  exact sub_pos.mpr F.lower

theorem load_pos : 0 < I.load := by
  have h := I.gpos
  have hu := sub_pos.mpr L.vp
  have hj := I.jp
  have hq := I.qp
  unfold load
  positivity

theorem loss_pos : 0 < I.loss := add_pos I.defect_pos I.load_pos

theorem tiny : 4 * (L.p - L.v) * I.j < 1 := I.small (sub_pos.mp I.defect_pos)

theorem sum_high : L.p + L.y < I.total := by
  unfold total
  linarith only [I.pZ,I.yΩ,L.up,L.vpos]

theorem sum_pos : L.p < I.total := (lt_add_of_pos_right L.p L.ypos).trans I.sum_high

theorem sum_low : I.q * I.total < 1 + 2 * (L.p + L.v) * I.q := by
  have hz := sub_pos.mpr I.pZ
  unfold total q
  field_simp
  linarith only [I.Ωp,L.uv]

theorem toll : I.loss + I.j * (1 + 2 * (L.p - L.v) * I.q) < I.q := by
  unfold loss defect load
  linarith only [I.strong]

theorem gap_pos : I.loss + I.q * I.j * I.total < I.q * (1 + 4 * L.v * I.j) := by
  linarith only [I.toll,mul_lt_mul_of_pos_left I.sum_low I.jp]

theorem based : I.loss < I.q * I.j * (L.W.coeff 3 + L.W.coeff 4 * I.total) := by
  have hh : I.W - I.Z < L.W.coeff 3 + L.W.coeff 4 * I.total + (L.p - L.v) := by
    have ht := I.third
    unfold total at *
    linarith only [ht,I.small_start,I.Ωp,L.vy]
  have hid : I.q - I.j = I.q * I.j * (I.W - I.Z) := by
    have hz := sub_pos.mpr I.pZ
    have hw := sub_pos.mpr I.pW
    unfold q j
    field_simp
    ring
  linarith only [I.toll,hid,mul_lt_mul_of_pos_left hh (mul_pos I.qp I.jp),
    mul_pos (mul_pos I.qp I.jp) (sub_pos.mpr L.vp)]

end Plot

end
end SPR.N9.Quartet

