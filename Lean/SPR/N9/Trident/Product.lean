import SPR.N9.Trident.Shares

/-!
# The geometric and arithmetic bounds keep the local gain
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates
open SPR.N8.Triple (Envelope above below)

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

def prod := (1 + x I) * (1 + y R) * (1 + z R)

theorem gp : 0 ≤ g R := (add_pos (add_pos (xp I) (yp R)) (zp R)).le

theorem product : R.Y * B.v = I.gain B.v * B.L.val B.v * prod R := by
  have h₁ := sub_pos.mpr I.bv
  have h₂ := sub_pos.mpr R.fv
  have h₃ := sub_pos.mpr R.gv
  unfold prod x y z
  field_simp
  linarith only [congrArg (fun a : ℝ => a * B.v) R.normalize]

theorem ys : I.gain B.v * B.L.val B.v ≤ R.Y * B.v := by
  rw [product]
  apply le_mul_of_one_le_right (mul_pos (I.gain_pos B.vpos) R.Lpos).le
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (xp I).le) (le_add_of_nonneg_right (yp R).le))
    (le_add_of_nonneg_right (zp R).le)

theorem linear : R.Y * B.v - I.gain B.v * B.L.val B.v ≤ R.Y * B.v * g R := by
  have he : 1 - g R ≤ 1 / prod R := below (xp I).le (yp R).le (zp R).le
  have hh : 0 < prod R := mul_pos (mul_pos (add_pos zero_lt_one (xp I))
    (add_pos zero_lt_one (yp R))) (add_pos zero_lt_one (zp R))
  rw [le_div_iff₀ hh] at he
  rw [product]
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos (I.gain_pos B.vpos) R.Lpos).le]

theorem mean : R.Y * B.v ≤ I.gain B.v * B.L.val B.v * (1 + g R / 3) ^ 3 := by
  rw [product]
  exact mul_le_mul_of_nonneg_left (above (xp I).le (yp R).le (zp R).le)
    (mul_pos (I.gain_pos B.vpos) R.Lpos).le

end
end SPR.N9.Trident

