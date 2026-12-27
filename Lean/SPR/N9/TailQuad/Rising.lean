import SPR.N9.TailQuad.Kernel

/-!
# The same two residues bound a chord by both endpoint derivatives
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

namespace Tail.Kernel
variable (G : Kernel)

def secant (z x : ℝ) := G.A/((G.p-z)*(G.p-x)) - G.B/((G.q-z)*(G.q-x))

theorem chord {z x : ℝ} (hz : z < x) (hp : x < G.p) :
    G.value x - G.value z = (x-z)*G.secant z x := by
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr (hz.trans hp)
  have h₃ := sub_pos.mpr (hp.trans G.pq)
  have h₄ := sub_pos.mpr (hz.trans (hp.trans G.pq))
  unfold value secant
  field_simp
  ring

theorem rise {z x : ℝ} (hz : z < x) (hs : G.s ≤ x) (hp : x < G.p) :
    0 < G.secant z x := by
  have hd := G.dominates hs hp
  unfold secant
  rw [mul_comm (G.p-z),mul_comm (G.q-z),← div_div,← div_div]
  exact sub_pos.mpr (div_lt_div₀ hd
    (sub_le_sub_right G.pq.le _) (div_pos G.a (sub_pos.mpr hp)).le
    (sub_pos.mpr (hz.trans hp)))

theorem secant_low {z x : ℝ} (hz : z < x) (hp : x < G.p) :
    (G.p-z)*G.slope z < (G.p-x)*G.secant z x := by
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr (hz.trans hp)
  have h₃ := sub_pos.mpr (hp.trans G.pq)
  have h₄ := sub_pos.mpr (hz.trans (hp.trans G.pq))
  unfold slope secant
  field_simp
  have h := mul_pos G.b (mul_pos (sub_pos.mpr G.pq) (sub_pos.mpr hz))
  linarith only [mul_pos h₁ h,mul_pos h₂ h]

theorem secant_high {z x : ℝ} (hz : z < x) (hp : x < G.p) :
    (G.p-z)*G.secant z x < (G.p-x)*G.slope x := by
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr (hz.trans hp)
  have h₃ := sub_pos.mpr (hp.trans G.pq)
  have h₄ := sub_pos.mpr (hz.trans (hp.trans G.pq))
  unfold slope secant
  field_simp
  have h := mul_pos G.b (mul_pos (sub_pos.mpr G.pq) (sub_pos.mpr hz))
  linarith only [mul_pos h₁ h,mul_pos h₂ h]

end Tail.Kernel

end
end SPR.N9.FreePin.Layout
