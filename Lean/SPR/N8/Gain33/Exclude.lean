import SPR.N8.Gain33.Choose

/-!
# The short translated pivot is incompatible with the physical pole readings
-/

namespace SPR.N8.Gain33

noncomputable section

open GainTables33 Gram

open Intersection

namespace Scene

variable (B : Scene)

/-- Four constraints on the two residues in the same reference frame.
A and b are the residues themselves. The intercept and cost use
the same P, Q at both occurrences. -/
structure Poles where
  P : ℝ
  Q : ℝ
  g : ℝ
  A : ℝ
  b : ℝ
  gp : 0 < g
  gz : g < B.z
  Ap : 0 < A
  bp : 0 < b
  pp : 0 < P
  pd : P < B.D
  dq : B.D < Q
  ql : Q < B.L

namespace Poles

variable {B} (T : B.Poles)

def aL := (1 - T.g / B.U) * T.P * T.Q / ((T.P + T.g) * (T.Q + T.g))
def aR := (1 + B.L / B.U) * T.P * T.Q / ((B.L - T.P) * (B.L - T.Q))

/-- The lower bound for the limiting secant and the loss from y
are retained separately. -/
structure Readings : Prop where
  v : T.A / (B.E - T.g) + T.b / (B.E + B.L) ≤ 1
  x : 1 + B.m * B.price ≤ T.A / (B.z - T.g) + T.b / (B.z + B.L)
  p : 1 / B.n < T.b / B.L * (1 - T.aR) - T.A / T.g * (1 - T.aL)
  y : B.D * B.j < T.A / T.g * T.aL - T.b / B.L * T.aR

variable (H : B.Valid) {X : ℝ} (hs : 1 < X * (B.z + B.L))

/-- One application of the general intersection lemma. -/
def toModel (H : B.Valid) (hs : 1 < X * (B.z + B.L)) : Model where
  E := B.E
  Z := B.z
  U := B.U
  L := B.L
  D := B.D
  V := 1
  W := 1 / B.n
  X := X
  C := B.D * B.j
  P := T.P
  Q := T.Q
  zp := H.zp
  ze := lt_add_of_pos_right _ H.mp
  zu := (lt_add_of_pos_left _ one_pos).le.trans (le_add_of_nonneg_right H.up)
  pp := T.pp
  pd := T.pd
  dq := T.dq
  ql := T.ql
  wp := one_div_pos.mpr H.np
  wv := (div_lt_one H.np).mpr H.n1
  cp := mul_pos H.dp H.jp
  sign := hs

include H hs in
theorem transfer (h : T.Readings) (hx : X ≤ B.price) :
    B.Clash (B.z * (X * (B.z + B.L) - 1) / (X * (B.z + B.L) + B.ν * B.L)) := by
  have h₁ : 1 + (B.E - B.z) * X ≤ T.A / (B.z - T.g) + T.b / (B.z + B.L) := by
    rw [E, add_sub_cancel_left]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hx H.mp.le) _).trans h.x
  obtain ⟨hg, hz, hr, hb, hc⟩ := (T.toModel H hs).transfer T.gp T.gz T.Ap T.bp h.v h₁ h.p h.y
  have ht : (T.toModel H hs).L - (T.toModel H hs).D = B.t := add_sub_cancel_left _ _
  have he : (T.toModel H hs).C / (T.toModel H hs).D = B.j :=
    mul_div_cancel_left₀ _ H.dp.ne'
  rw [ht, he] at hc
  exact ⟨hg, hz, hr, hb, hc⟩

include H in
/-- Short-range exclusion, with no regularity or strictness assumptions on
the original width coefficients. -/
theorem exclude (h : T.Readings) : False := by
  obtain ⟨r, K, hc⟩ := H.select
  obtain ⟨x, hx, hs, he⟩ := K.choose
  rw [← he] at hc
  exact hc (T.transfer H hs h hx)

end Poles
end Scene

end
end SPR.N8.Gain33
