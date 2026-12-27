import SPR.N8.Five.Extra

/-!
# The common positive denominator for the two derivative tests
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Interp

variable {B : Data} (I : Interp B)

def divisor (B : Data) (F : ℝ[X]) (z : ℝ) := (z-B.r)*(z-B.s)*F.eval z

theorem decompose {F : ℝ[X]} (w : Width F) {z : ℝ} (hz : B.y < z) :
    divisor B F z * I.G F z * (z - I.β) ^ 2 = B.R B.L z * B.U z ^ 2 := by
  have hu := B.vy.trans hz
  have h₁ := B.ypos.trans hz
  have h₂ := w.pos _ h₁
  have h₃ := sub_pos.mpr (I.bv.trans hu)
  have h₄ := sub_pos.mpr (B.sv.trans hu)
  have h₅ := sub_pos.mpr (B.ra.trans (B.av.trans hu))
  unfold divisor G pairDiv cubicDiv M frac Layout.U Layout.R
  simp only [sub_zero]
  field_simp

theorem first {F : ℝ[X]} (w : Width F) {z : ℝ} (hz : B.y < z) :
    divisor B F z * (I.G F z * I.Zend z ^ 2) = B.S B.L z := by
  have hu := B.Ulate (B.vy.trans hz)
  rw [Zend,Layout.S,div_pow,mul_pow,← mul_div_assoc,← mul_div_assoc,
    ← mul_assoc,← mul_assoc,I.decompose w hz]
  field_simp

theorem rest {F : ℝ[X]} (w : Width F) (C : ℝ → ℝ) {z : ℝ} (hz : B.y < z) :
    divisor B F z * I.J F C z * (z - I.β) ^ 2 =
      B.U z ^ 2 * (B.D.eval z / I.ω * C z) := by
  have hu := B.vy.trans hz
  have h₁ := B.ypos.trans hz
  have h₂ := w.pos _ h₁
  have h₃ := sub_pos.mpr (I.bv.trans hu)
  have h₄ := sub_pos.mpr (B.sv.trans hu)
  have h₅ := sub_pos.mpr (B.ra.trans (B.av.trans hu))
  have h₆ := I.wp
  unfold divisor J cubicDiv M frac Layout.U
  field_simp

theorem secondReading {F : ℝ[X]} (w : Width F) {C : ℝ → ℝ}
    (he : ∀ t, (t - I.β) ^ 2 * B.Q₀ t = (I.ζ * (t - I.Ω)) ^ 2 * B.R B.L t + B.D.eval t / I.ω * C t)
    {z : ℝ} (hz : B.y < z) :
    divisor B F z * (I.G F z * I.Aend z ^ 2 + I.J F C z) = B.q z := by
  apply mul_right_cancel₀ (sq_pos_of_pos (sub_pos.mpr (I.bv.trans (B.vy.trans hz)))).ne'
  rw [Data.q,B.odd,mul_add,add_mul,I.rest w C hz,Aend]
  linear_combination (I.ζ*(z-I.Ω))^2*I.decompose w hz - B.U z^2*he z

end Interp

end
end SPR.N8.Five
