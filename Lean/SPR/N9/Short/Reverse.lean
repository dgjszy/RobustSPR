import SPR.N9.Short.Flip

/-!
# The seven possible positive cells in the single-end reversal
-/

namespace SPR.N9.Short

open Polynomial SPR.N8.View Bands

variable {D : Shift.Data} {r : ℕ} {up : Bool}

private theorem swap (e : Bool) (h : r ≤ 8) :
    choice (!e) (8-r) = choice e r := by
  interval_cases r <;> cases e <;> decide

noncomputable def Pin.reverse (h : D.Valid) (hr : r ≤ 7)
    (hl : 1 ≤ r)
    (hs : (if !up then 8 - r + 1 else 8 - r - 1) + (if up then r + 1 else r - 1) = 8)
    (a : Shift.Pin D (8 - r) (!up)) : Pin (Data.flip D) r up where
  t := a.t⁻¹
  pos := inv_pos.mpr a.pos
  left i hi hm := (inv_lt_inv₀ (h.wpos (9-i) (by omega) (by omega)) a.pos).mpr
    (a.right (9-i) (by omega) (by omega))
  right i hi hm := (inv_lt_inv₀ a.pos (h.wpos (9-i) (by omega) (by omega))).mpr
    (a.left (9-i) (by omega) (by omega))
  before e u k he hl := by
    have hk := Shift.invert_level e k
    exact (inv_lt_inv₀ a.pos (h.zpos _ _ _)).mpr (a.after (!e) u k.rev
      ((swap e (by omega : r ≤ 8)).trans he) (by omega))
  after e u k he hl := by
    have hk := Shift.invert_level e k
    exact (inv_lt_inv₀ (h.zpos _ _ _) a.pos).mpr (a.before (!e) u k.rev
      ((swap e (by omega : r ≤ 8)).trans he) (by omega))
  sign e := by
    rw [← swap e (by omega : r ≤ 8)]
    cases e
    · change Signed _ (((D.P true).reflect 4).eval a.t⁻¹)
      rw [reflected h.hi a.pos]
      exact (a.sign true).left (pow_pos (inv_pos.mpr a.pos) _)
    change Signed _ (((D.P false).reflect 3).eval a.t⁻¹)
    rw [reflected h.lo a.pos]
    exact (a.sign false).left (pow_pos (inv_pos.mpr a.pos) _)
  zero u v hu hv := by
    have h₁ := (swap true (by omega : r ≤ 8)).trans hv
    have h₂ := (swap false (by omega : r ≤ 8)).trans hu
    rw [Data.reverse h _ _ a.pos,a.zero v u h₁ h₂,mul_zero]

end SPR.N9.Short


