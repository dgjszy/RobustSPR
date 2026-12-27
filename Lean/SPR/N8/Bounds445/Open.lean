import SPR.N8.Bounds445.Fits

/-!
# Membership prevents every empty-box comparison
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

private theorem pair {x : ℝ} {i j : ℕ} (h : Lo i x) (k : Hi j x) : i ≤ j :=
  vle.mp (h.le.trans k.le)

private theorem strict {x : ℝ} {i : ℕ} (h : Lo i x) (hx : x < 1) : i < unit :=
  vlt.mp ((h.le.trans_lt hx).trans_eq vone.symm)

include h

theorem alive : b.dead = false := by
  have hH : 0 < b.H := h.H.pos P.G.Hp
  simp only [Cell.dead, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, and_assoc,
    beq_eq_false_iff_ne]
  exact ⟨pair h.x h.X, pair h.l h.L, pair h.i h.I, pair h.b h.B, pair h.h h.H,
      pair h.d h.D, pair h.t h.T, pair h.j h.J, pair h.m h.M, pair h.n h.N,
      pair h.u h.U, pair h.v h.V, pair h.k h.K, pair h.r h.R, pair h.z h.Z,
      pair h.q h.Q,
    strict h.m P.M1, strict h.i P.G.i1, strict h.d P.G.δ1,
    (h.B.pos P.G.bp).ne', (h.J.pos P.G.Jpos).ne', (h.T.pos P.G.tpos).ne',
    (h.Z.pos P.G.zp).ne', (h.K.pos P.G.kp).ne', (h.L.pos P.lamp).ne', hH.ne',
    (h.wide.pos P.G.Up).ne'⟩

end Fits

end
end SPR.N8.Bounds445
