import SPR.N8.Gain33.Prices

/-!
# Matching an auxiliary pole to a cleared polynomial row
-/

namespace SPR.N8.Gain33

noncomputable section

open GainTables33 Gram

open Scene

/-- The row records a positive choice of pole and a lower slope.
The inequality on A₀ allows a decrease at the chart edge. -/
structure Ticket (B : Scene) (r : Input ℝ) : Prop where
  valid : B.Valid
  z : r.z = B.z
  D : r.D = B.D
  t : r.t = B.t
  u : r.u = B.u
  bp : 0 < r.b
  F : r.F = r.b * B.E
  mp : 0 < r.M
  ap : 0 < r.A₀
  small : r.A₀ ≤ r.X * (r.z + r.L) - r.M * r.z
  price : r.X ≤ B.price * (r.z * r.M)

namespace Ticket

variable {B : Scene} {r : Input ℝ} (T : Ticket B r)

include T

theorem n : r.n = B.n := by rw [Input.n, T.z]; rfl
theorem L : r.L = B.L := by rw [Input.L, T.D, T.t]; rfl
theorem U : r.U = B.U := by rw [Input.U, T.n, T.u]; rfl
theorem K : r.K = B.k := by rw [Input.K, T.n, T.z, T.u]; rfl
theorem den : r.B = B.den := by rw [Input.B, Input.δ, T.U, T.n, T.u, T.D, T.z]; rfl

theorem fp : 0 < r.F := T.F.trans_gt (mul_pos T.bp T.valid.ep)
theorem zp : 0 < r.z := T.z.trans_gt T.valid.zp
theorem np : 0 < r.n := T.n.trans_gt T.valid.np
theorem dp : 0 < r.B := T.den.trans_gt T.valid.denp

theorem xp : 0 < r.X := by
  have h := (mul_pos T.mp T.zp).trans (sub_pos.mp (T.ap.trans_le T.small))
  exact pos_of_mul_pos_left h (add_pos T.zp (T.L.trans_gt T.valid.lp)).le

theorem Y : r.Y = r.F * r.z * r.n * r.B * B.ν := by
  have e := T.valid.ep
  have hn := T.valid.np
  have hz := T.valid.zp
  have hd := T.valid.denp
  rw [Input.Y, T.F, T.z, T.den, T.D, T.K, T.n, Scene.ν, Scene.j]
  field_simp
  unfold Scene.n
  ring

theorem H : r.H = r.F * r.n * r.B *
    (r.X * (r.z + r.L) + r.z * r.M * B.ν * r.L) := by
  rw [Input.H, T.Y]
  ring

theorem hp : 0 < r.H := by
  rw [T.H]
  exact mul_pos (mul_pos (mul_pos T.fp T.np) T.dp)
    (add_pos (mul_pos T.xp (add_pos T.zp (T.L.trans_gt T.valid.lp)))
      (mul_pos (mul_pos (mul_pos T.zp T.mp) T.valid.νp) (T.L.trans_gt T.valid.lp)))

theorem gp : 0 < r.G := mul_pos (mul_pos (mul_pos (mul_pos T.fp T.zp) T.np) T.dp) T.ap

theorem pos : 0 < r.G / r.H := div_pos T.gp T.hp

theorem ratio : r.G / r.H =
    B.z * r.A₀ / (r.X * (B.z + B.L) + B.z * r.M * B.ν * B.L) := by
  rw [Input.G, T.H, show r.F * r.z * r.n * r.B * r.A₀ =
    r.F * r.n * r.B * (r.z * r.A₀) by ring,
    mul_div_mul_left _ _ (mul_pos (mul_pos T.fp T.np) T.dp).ne', T.L, T.z]

end Ticket

end
end SPR.N8.Gain33
