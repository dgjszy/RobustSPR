import SPR.N9.Twin.Pair

/-!
# Compare root charges by differentiating only with respect to the root
-/
namespace SPR.N9.Twin
noncomputable section

open Set

theorem odds_strict {x y : ℝ} (h : x < y) (hy : y < 1) : odds x < odds y := by
  rw [odds,odds,div_lt_div_iff₀ (sub_pos.mpr (h.trans hy)) (sub_pos.mpr hy)]
  linarith only [h]

/-- Nested intervals with the same product of odds. -/
structure Nest (P Q : Segment) : Prop where
  left : P.x ≤ Q.x
  right : Q.y ≤ P.y
  prod : odds P.x * odds P.y = odds Q.x * odds Q.y

variable {P Q : Segment}
namespace Nest
variable (N : Nest P Q)
include N

theorem sums : odds Q.x + odds Q.y ≤ odds P.x + odds P.y := by
  rcases N.left.eq_or_lt with h|h
  · have hh := N.right
    rcases hh.eq_or_lt with g|g
    · rw [h,g]
    rw [h]
    exact add_le_add_right (odds_strict g P.y1).le _
  have h₁ := odds_strict h Q.x1
  have h₂ := odds_strict (h.trans Q.xy) Q.y1
  have hp : 0 < odds P.x := div_pos P.xp (sub_pos.mpr P.x1)
  apply le_of_mul_le_mul_left _ hp
  linarith only [N.prod,mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]

theorem diff (r : ℝ) :
    P.denom r - Q.denom r = r * (r - 1) *
      (odds P.x + odds P.y - (odds Q.x + odds Q.y)) := by
  unfold Segment.denom
  linear_combination (1 - r) ^ 2 * N.prod

theorem denom_pos {r : ℝ} (h : r < P.x ∨ P.y < r) :
    0 < P.denom r ∧ 0 < Q.denom r := by
  have hh (T : Segment) (ht : r < T.x ∨ T.y < r) : 0 < T.denom r := by
    rw [T.factors]
    refine div_pos ?_ (mul_pos (sub_pos.mpr T.x1) (sub_pos.mpr T.y1))
    rcases ht with ha|ha
    · exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans T.xy))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (T.xy.trans ha)) (sub_neg.mpr ha)
  exact ⟨hh _ h,hh _ (h.imp (fun a => a.trans_le N.left) (fun a => N.right.trans_lt a))⟩

theorem move {r : ℝ} (h : r < P.x ∨ P.y < r) :
    HasDerivAt (fun u => Q.val u - P.val u)
      (1 / Q.denom r - 1 / P.denom r) r := by
  rcases h with h|h
  · have g := h.trans_le N.left
    exact (Q.deriv g.ne' (g.trans Q.xy).ne').sub (P.deriv h.ne' (h.trans P.xy).ne')
  have g := N.right.trans_lt h
  exact (Q.deriv (Q.xy.trans g).ne g.ne).sub (P.deriv (P.xy.trans h).ne h.ne)
end Nest

end
end SPR.N9.Twin
