import SPR.N9.Normal.Flip

/-!
# Physical reciprocal pins including both outer cells

The source sum condition covers the occurrences of 0 and 8 without
evaluating a phase at a missing endpoint.
-/

namespace SPR.N9.Normal

open Polynomial SPR.N8.View Bands

variable {D : Data} {r : ℕ} {up : Bool}

private theorem swap (e : Bool) (h : r ≤ 8) :
    choice (!e) (8-r) = choice e r := by
  interval_cases r <;> cases e <;> decide

noncomputable def Pin.reverse (h : D.Valid) (hr : r ≤ 8)
    (hs : (if !up then 8 - r + 1 else 8 - r - 1) + (if up then r + 1 else r - 1) = 8)
    (a : Pin D (8 - r) (!up)) : Pin D.flip r up where
  t := a.t⁻¹
  pos := inv_pos.mpr a.pos
  left i hi hm := (inv_lt_inv₀ (h.wpos (9-i) (by omega) (by omega)) a.pos).mpr
    (a.right (9-i) (by omega) (by omega))
  right i hi hm := (inv_lt_inv₀ a.pos (h.wpos (9-i) (by omega) (by omega))).mpr
    (a.left (9-i) (by omega) (by omega))
  before e u k he hl := by
    have hk := Shift.invert_level e k
    exact (inv_lt_inv₀ a.pos (h.zpos _ _ _)).mpr (a.after (!e) u k.rev
      ((swap e hr).trans he) (by omega))
  after e u k he hl := by
    have hk := Shift.invert_level e k
    exact (inv_lt_inv₀ (h.zpos _ _ _) a.pos).mpr (a.before (!e) u k.rev
      ((swap e hr).trans he) (by omega))
  sign e := by
    rw [← swap e hr,Data.flip,reflected (h.deg _) a.pos]
    exact (a.sign _).left (pow_pos (inv_pos.mpr a.pos) _)
  zero u v hu hv := by
    have h₁ := (swap true hr).trans hv
    have h₂ := (swap false hr).trans hu
    rw [h.reverse _ _ a.pos,a.zero v u h₁ h₂,mul_zero]

end SPR.N9.Normal

