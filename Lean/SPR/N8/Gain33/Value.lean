import SPR.N8.Gain33.Ticket

/-!
# Scaling identities for both auxiliary masses
-/

namespace SPR.N8.Gain33

noncomputable section

open GainTables33 Gram

namespace Ticket

variable {B : Scene} {r : Input ℝ} {g : ℝ} (T : Ticket B r) (e : r.G = g * r.H)

include T e

theorem Tscale : r.T = (B.D + g) * r.H := by
  rw [Input.T, T.D, e, add_mul]

theorem A0scale : r.Y * r.A₀ = B.ν * (g * r.H) := by
  rw [← e, T.Y, Input.G]
  ring

theorem Fscale : r.F₁ = r.H * (B.L + g) := by
  rw [Input.F₁, e, T.L]
  ring

theorem Ascale (hg : 0 < g) : r.A = r.b * r.H * ((B.L + g) * B.S g) := by
  rw [Input.A, T.A0scale e, T.F, T.L, Scene.S, mul_div_cancel₀ _ (add_pos T.valid.lp hg).ne']
  ring

theorem Rscale : r.R₀ = r.b * r.H * g * B.j := by
  rw [mul_assoc r.b, mul_comm r.H, ← e, Input.R₀, Input.G, T.F, T.K, T.z, T.n, T.den, Scene.j]
  have hn := T.valid.np
  have hz := T.valid.zp
  have hd := T.valid.denp
  field_simp

end Ticket

end
end SPR.N8.Gain33
