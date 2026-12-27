import SPR.N8.Tail56.Functions

/-!
# The divided spectra in the two physical scalings
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem decompose (b : Bool) {z : ℝ} (hz : B.y < z) :
    divs B b z * G I b z * (z - I.β) ^ 2 = B.R B.L z * B.U z ^ 2 := by
  have hu := B.vy.trans hz
  have h₁ := B.ypos.trans hz
  have h₂ : 0 < shift b z := by unfold shift; split <;> positivity
  have h₃ := sub_pos.mpr (I.bv.trans hu)
  have h₄ := sub_pos.mpr (B.sv.trans hu)
  have h₅ := sub_pos.mpr (B.ra.trans (B.av.trans hu))
  unfold divs Tail56.G residual pairDiv M frac Layout.U Layout.R
  simp only [sub_zero]
  field_simp

theorem first (b : Bool) {z : ℝ} (hz : B.y < z) :
    divs B b z * (G I b z * I.Zend z ^ 2) = B.S B.L z := by
  have hu := B.Ulate (B.vy.trans hz)
  rw [Zend,Layout.S,div_pow,mul_pow,← mul_div_assoc,← mul_div_assoc,
    ← mul_assoc,← mul_assoc,decompose I b hz]
  field_simp

theorem rest (b : Bool) (C : ℝ → ℝ) {z : ℝ} (hz : B.y < z) :
    divs B b z * J I b C z * (z - I.β) ^ 2 =
      B.U z ^ 2 * (B.D.eval z / I.ω * C z) := by
  have hu := B.vy.trans hz
  have h₁ := B.ypos.trans hz
  have h₂ : 0 < shift b z := by unfold shift; split <;> positivity
  have h₃ := sub_pos.mpr (I.bv.trans hu)
  have h₄ := sub_pos.mpr (B.sv.trans hu)
  have h₅ := sub_pos.mpr (B.ra.trans (B.av.trans hu))
  have h₆ := I.wp
  unfold divs Tail56.J M frac Layout.U
  field_simp

theorem secondReading (b : Bool) {C : ℝ → ℝ}
    (he : ∀ t, (t - I.β) ^ 2 * B.Q₀ t = (I.ζ * (t - I.Ω)) ^ 2 * B.R B.L t + B.D.eval t / I.ω * C t)
    {z : ℝ} (hz : B.y < z) :
    divs B b z * (G I b z * I.Aend z ^ 2 + J I b C z) = B.q z := by
  apply mul_right_cancel₀ (sq_pos_of_pos (sub_pos.mpr (I.bv.trans (B.vy.trans hz)))).ne'
  rw [Data.q,B.odd,mul_add,add_mul,rest I b C hz,Aend]
  linear_combination (I.ζ*(z-I.Ω))^2*decompose I b hz - B.U z^2*he z

end
end SPR.N8.Tail56
