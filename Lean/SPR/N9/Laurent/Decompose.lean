import SPR.N9.Laurent.Functions

/-!
# Exact cancellation of the simple pole in both spectra
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


open Tail56 (shift)
open Five (frac)

theorem decompose (b : Bool) {z : ℝ} (hz : F.A.y < z) :
    F.divs b z * F.G b z * ((z - F.I.ρ) * (z - F.β)) ^ 2 =
      F.B.R F.B.L (z - F.I.ρ) * (z * F.A.U z) ^ 2 := by
  have hu := F.A.vy.trans hz
  have h₁ := F.A.ypos.trans hz
  have h₂ : 0 < shift b z := by unfold shift; split <;> positivity
  have h₃ := sub_pos.mpr (F.bu.trans (F.A.uv.trans hu))
  have h₄ := sub_pos.mpr (F.A.sv.trans hu)
  have h₅ := sub_pos.mpr (F.A.ra.trans (F.A.av.trans hu))
  have h₆ := F.I.wp
  have h₇ := sub_pos.mpr (F.ry.trans hz)
  rw [Layout.R,← F.Leq,show z - F.I.ρ - F.B.τ = z - F.A.τ by simp only [A]; ring]
  unfold divs G main frac Layout.U
  field_simp

theorem first (b : Bool) {z : ℝ} (hz : F.A.y < z) :
    F.divs b z * (F.G b z * F.Z z ^ 2) = F.B.S F.B.L (z - F.I.ρ) := by
  have hu := F.Upos (F.A.vy.trans hz)
  have ht := F.A.ypos.trans hz
  rw [Z,Layout.S,← F.V,div_pow,mul_pow,← mul_div_assoc,← mul_div_assoc,
    ← mul_assoc,← mul_assoc,F.decompose b hz]
  field_simp

theorem rest (b : Bool) (C : ℝ → ℝ) (σ : ℝ) {z : ℝ} (hz : F.A.y < z) :
    F.divs b z * F.J b C σ z * ((z - F.I.ρ) * (z - F.β)) ^ 2 =
      F.A.U z ^ 2 * (F.D.eval z / F.I.ω * F.companion C σ z) := by
  have hu := F.A.vy.trans hz
  have h₁ := F.A.ypos.trans hz
  have h₂ : 0 < shift b z := by unfold shift; split <;> positivity
  have h₃ := sub_pos.mpr (F.bu.trans (F.A.uv.trans hu))
  have h₄ := sub_pos.mpr (F.A.sv.trans hu)
  have h₅ := sub_pos.mpr (F.A.ra.trans (F.A.av.trans hu))
  have h₆ := F.I.wp
  have h₇ := sub_pos.mpr (F.ry.trans hz)
  unfold divs J main kernel frac Layout.U
  field_simp

end Frame

end
end SPR.N9.Laurent

