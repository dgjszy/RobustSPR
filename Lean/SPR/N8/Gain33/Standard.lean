import SPR.N8.Gain33.Cancel

/-!
# Reading the three cleared entries at the auxiliary pole
-/

namespace SPR.N8.Gain33

noncomputable section

open GainTables33 Gram

namespace Ticket

variable {B : Scene} {r : Input ℝ} {g : ℝ} (T : Ticket B r)
  (e : r.G = g * r.H) (C : B.Clash g)

include T e C

theorem clearedW :
    r.W = (B.I g - B.J g - B.Z g) *
      ((B.D + g) * B.t * B.U * (r.b * B.n * r.H ^ 2)) := by
  rw [Input.W, T.Ascale e C.gp, T.Rscale e, T.n, T.U, T.t, T.L, T.D, e,
    ← mul_assoc (B.I g - B.J g - B.Z g), Scene.cancel T.valid C]
  have hn := T.valid.np
  field_simp
  ring

theorem clearedPQ :
    r.P * r.Q = B.J g * B.Z g *
      ((B.D + g) * B.t * B.U * (r.b * B.n * r.H ^ 2)) ^ 2 := by
  rw [Input.P, Input.Q, T.Ascale e C.gp, T.Rscale e, T.n, T.U, T.L, T.t, T.Tscale e,
    mul_pow _ (r.b * B.n * r.H ^ 2), ← mul_assoc (B.J g * B.Z g), Scene.cross T.valid]
  ring

/-- A verified ordinary chart excludes the strict comparison. -/
theorem standard (h : r.standard.Good) : False := by
  have hd := mul_pos (mul_pos (mul_pos (add_pos T.valid.dp C.gp) T.valid.tp)
    T.valid.Up) (mul_pos (mul_pos T.bp T.valid.np) (sq_pos_of_pos T.hp))
  have hh := Scene.scaled T.valid C hd (T.clearedW e C) (T.clearedPQ e C)
  have h' := h.2.2
  change r.W + r.P + r.Q - r.P - r.Q ≤ 2 * Real.sqrt (r.P * r.Q) at h'
  linarith only [hh, h']

end Ticket

end
end SPR.N8.Gain33
