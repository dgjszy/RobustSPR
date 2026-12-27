import SPR.N8.Chord.JointCost
import SPR.N8.Chord.LowScaling

/-!
# Excluding a fifth contact in cell five

The joint cost is subtracted once. Its strict upper bound implies
negativity of the very same expression proved nonnegative by the table.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

theorem penalty_eq :
    (P.p - P.invA * P.L) * P.penalty =
      (P.L - P.Y) / P.Y * (P.dual - P.invA * P.Y) * P.invA := by
  rw [penalty,mul_div_cancel₀ _ P.denom.ne']
  ring

theorem lost :
    P.invA * (P.prod * ((P.v + 2 * P.w) / P.R)) = P.θ ^ 2 * (P.v + 2 * P.w) := by
  rw [← mul_assoc,P.prod_eq,mul_left_comm P.invA,← mul_assoc,P.Ai_eq,one_mul,P.θq]
  ring

set_option maxHeartbeats 800000 in
-- Collect the simultaneous change of the two endpoint slopes and the M coefficient.
/-- The exact loss between the necessary inequality and the low-ratio table. -/
theorem loss_eq :
    low P.A P.T P.H P.L P.X P.Y P.R P.p P.q P.prod P.ell P.ratio P.dual =
      P.unscaled + (P.p - P.invA * P.L) * (P.charge - P.limit) := by
  unfold low
  dsimp only
  rw [show 1/P.A = P.invA from rfl]
  unfold unscaled gap mid charge cost limit
  rw [P.first_eq,P.last_eq]
  linear_combination (P.p-P.invA*P.L)*P.lost-(P.v+P.w)*P.penalty_eq

/-- The fifth selected row cannot change to the upper even endpoint. -/
theorem no_switch (hs : P.switched = true) : False := by
  obtain ⟨F⟩ := P.sheets
  have h := P.low_nn hs
  rw [P.loss_eq] at h
  exact (add_neg (P.unscaled_neg F hs)
    (mul_neg_of_pos_of_neg P.denom (sub_neg.mpr (P.charge_lt hs)))).not_ge h

end
end SPR.N8.Back.Expanded
