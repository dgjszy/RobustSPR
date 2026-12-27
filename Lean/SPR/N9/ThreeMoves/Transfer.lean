import SPR.N9.ThreeMoves.Positions

/-!
# Sign preservation away from the moved intervals
-/
namespace SPR.N9.Relocate.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

theorem move_fixed {t g e a : ℝ}
    (h : C.shiftedStrip.eval a = 0 ∨ (C.sheet false true).eval a = 0) :
    (C.moved g e t).eval a = (C.trial t e e).eval a := by
  rw [moved_read]
  rcases h with h|h <;> simp [h]

/-- At a zero of the second summand, only the direction of the first term matters. -/
theorem move_sign {t g e a : ℝ} {s : Bool}
    (hg : 0 < g) (he : 0 < e) (ha : 0 ≤ a)
    (hi : a ≠ C.i) (hk : a ≠ C.k) (hn : a ≠ C.n)
    (hr : 0 < C.multiplierRatio a) (hs : C.second a = 0)
    (ht : a ≤ t ∧ t ≤ C.cutPoint ∨ C.cutPoint ≤ a ∧ t ≤ a)
    (hb : Signed s ((C.trial t e e).eval a)) :
    Signed s ((C.moved g e t).eval a) := by
  have hp : 0 < e*a+e := add_pos_of_nonneg_of_pos (mul_nonneg he.le ha) he
  let L := C.strip.eval a * (C.sheet false true).eval a
  have hL : (C.trial t e e).eval a = L*(t-a)*(e*a+e) := by
    rw [trial_read,hs]
    unfold L
    ring
  have hM : (C.moved g e t).eval a = (C.trial t e e).eval a +
      L*(C.cutPoint-a)*(C.multiplierRatio a*(g*a)) := by
    rw [moved_read,shifted_formula C hi hk hn]
    unfold L
    ring
  have hsgn : 0 ≤ (t-a)*(C.cutPoint-a) := by
    rcases ht with h|h
    · exact mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr (h.1.trans h.2))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.2) (sub_nonpos.mpr h.1)
  have aux : 0 ≤ (C.trial t e e).eval a *
      (L*(C.cutPoint-a)*(C.multiplierRatio a*(g*a))) := by
    rw [hL]
    convert mul_nonneg (mul_nonneg (sq_nonneg L) hsgn)
      (mul_nonneg hp.le (mul_nonneg hr.le (mul_nonneg hg.le ha))) using 1
    ring
  rw [hM]
  cases s
  · exact add_neg_of_neg_of_nonpos hb (nonpos_of_mul_nonneg_right aux hb)
  exact add_pos_of_pos_of_nonneg hb (nonneg_of_mul_nonneg_right aux hb)

end
end SPR.N9.Relocate.Layout
