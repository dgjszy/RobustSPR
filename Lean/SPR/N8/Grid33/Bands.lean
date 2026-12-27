import SPR.N8.Grid33.Basic

/-!
# Bands at the translated origin and the retained upper even axis
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five


variable {K : Box 8} (u : Shift.Run K)

/-- Positions in the original root bands measured from α. -/
def mark (j : Fin 7) (e : Bool) := bandPoint u.base.stable j e - u.α

theorem mark_lt {i j : Fin 7} {e v : Bool} (h : rootIndex i e < rootIndex j v) :
    mark u i e < mark u j v :=
  sub_lt_sub_right (sourceRootEvents_strictMono u.base.stable u.base.failed h) _

theorem mark_pos (i : Fin 7) (e : Bool) (h : rootIndex 0 false < rootIndex i e) :
    0 < mark u i e := sub_pos.mpr (sourceRootEvents_strictMono u.base.stable u.base.failed h)

theorem lower (j : Fin 7) (hj : j.val % 2 = 0) :
    u.A.eval (mark u j false) = 0 := by
  rw [Shift.Run.A, Shift.even_lower, taylor_eval, mark, sub_add_cancel]
  have hh := bandPoint_values u.base.stable j false false
  dsimp only at hh
  rw [if_pos hj] at hh
  exact hh.1

theorem odd (j : Fin 7) (hj : j.val % 2 ≠ 0) (v : Bool) :
    (u.H v).eval (mark u j v) = 0 := by
  rw [Shift.Run.H, Shift.odd, taylor_eval, mark, sub_add_cancel]
  have hh := bandPoint_values u.base.stable j v false
  dsimp only at hh
  rw [if_neg hj] at hh
  exact hh.1

theorem lowerSign (j : Fin 7) (hj : j.val % 2 ≠ 0) (v : Bool) :
    Signed (quadrantEvenNegative j) (u.A.eval (mark u j v)) := by
  rw [Shift.Run.A, Shift.even_lower, taylor_eval, mark, sub_add_cancel]
  have hh := bandPoint_values u.base.stable j v false
  dsimp only at hh
  rw [if_neg hj] at hh
  exact hh.2

/-- At the odd band the two original even readings have a common sign.
This includes the case that the retained fraction is exactly one. -/
theorem upperSign (j : Fin 7) (hj : j.val % 2 ≠ 0) (v : Bool) :
    Signed (quadrantEvenNegative j) (u.F.eval (mark u j v)) := by
  have hh := bandPoint_values u.base.stable j v true
  dsimp only at hh
  rw [if_neg hj] at hh
  have h₁ := lowerSign u j hj v
  have h₂ := hh.2
  rw [Shift.Run.A, Shift.even_lower, taylor_eval, mark, sub_add_cancel] at h₁
  rw [u.upper_eval, Shift.Run.A, Shift.even_lower, taylor_eval, mark, sub_add_cancel,
    ← evenEnd_gap, eval_sub]
  unfold Signed at h₁ h₂ ⊢
  split_ifs at h₁ h₂ ⊢
  · linarith only [mul_neg_of_pos_of_neg u.retained.1 h₂,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u.retained.2) h₁.le]
  · linarith only [mul_pos u.retained.1 h₂,
      mul_nonneg (sub_nonneg.mpr u.retained.2) h₁.le]

theorem higher (j : Fin 7) (hj : j.val % 2 = 0) (hp : 0 < mark u j false) :
    0 < u.F.eval (mark u j false) :=
  (lower u j hj).symm.trans_lt (u.even_gap_pos hp.le)

end
end SPR.N8.Grid33
