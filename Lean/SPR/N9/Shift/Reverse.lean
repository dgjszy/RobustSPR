import SPR.N9.Shift.Inverted

/-!
# Reversal of a single marked contact

The original sign determines the opposite height. Neither endpoint
of a width is replaced by an artificial pointwise extremum.
-/

namespace SPR.N9.Shift

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b f : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r : ℕ} {up : Bool}

open SPR.N8.View

private theorem swap (e : Bool) (h : r ≤ 8) :
    choice (!e) (8-r) = choice e r := by
  interval_cases r <;> cases e <;> decide

private theorem source (up : Bool) (hr : 1 ≤ r) (hs : r ≤ 7) :
    (if !up then 8-r+1 else 8-r-1) + (if up then r+1 else r-1) = 8 := by
  cases up <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]
    <;> omega

noncomputable def reverse (hz : d.chart.zero = false) (ht : d.chart.top) (hr : 1 ≤ r)
    (hs : r ≤ 7) (a : Mark R (8 - r) (!up)) : Pin (invert R) r up where
  t := a.x⁻¹
  pos := inv_pos.mpr a.pos
  left i hi hm := (inv_lt_inv₀ (invert_pos R hz i hi (by omega)) a.pos).mpr
    (a.right (9-i) (by omega) (by have := R.degree8; omega))
  right i hi hm := (inv_lt_inv₀ a.pos (invert_pos R hz i (by omega) hm)).mpr
    (a.left (9-i) (by omega) (by omega))
  before e u k he hl := by
    have h₁ := source up hr hs
    have h₂ := invert_level e k
    exact (inv_lt_inv₀ a.pos (root_pos _ _ _ _)).mpr (a.after (!e) u k.rev
      ((swap e (by omega : r ≤ 8)).trans he) (by omega))
  after e u k he hl := by
    have h₁ := source up hr hs
    have h₂ := invert_level e k
    exact (inv_lt_inv₀ (root_pos _ _ _ _) a.pos).mpr (a.before (!e) u k.rev
      ((swap e (by omega : r ≤ 8)).trans he) (by omega))
  sign := by
    intro e
    have hh := swap e (by omega : r ≤ 8)
    rw [← hh]
    cases e
    · change Signed _ (((oddAxis b).reflect 3).eval a.x⁻¹)
      rw [reflected (low_degree R ht) a.pos]
      exact (odd_sign a).left (pow_pos (inv_pos.mpr a.pos) _)
    change Signed _ (((evenAxis b).reflect 4).eval a.x⁻¹)
    rw [reflected (show (evenAxis b).natDegree ≤ 4 from evenAxis_degree_le R.ref.degree) a.pos]
    exact (a.sign false).left (pow_pos (inv_pos.mpr a.pos) _)
  zero u v hu hv := by
    have h₁ := (swap true (by omega : r ≤ 8)).trans hv
    have h₂ := (swap false (by omega : r ≤ 8)).trans hu
    rw [invert_eval R ht _ _ a.pos,a.zero v u h₁ h₂,mul_zero]

end SPR.N9.Shift

