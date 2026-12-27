import SPR.N9.LastHermite.Difference
import SPR.N8.Middle.Width

/-!
# Cancelling one of the early poles of the ordinary width

After cancellation the only term outside the reflected Newton cone
is linear. Keep its coefficient, including when the quartic term vanishes.
-/
namespace SPR.N9.LastHermite
noncomputable section
open PinCone Set Polynomial SPR.N8
variable {s a b k : ℝ} {W : ℝ[X]}

/-- The part of the terminal values containing the actual width. -/
def weight (a b k : ℝ) (W : ℝ[X]) (t : ℝ) :=
  k * W.eval t / ((t - a) ^ 2 * (t - b) ^ 2)

set_option maxHeartbeats 800000 in
-- Normalize the five monomials against the same pair of squared denominators.
theorem strip (h : Middle.Width W) (ha : 0 < a) (hab : a < b) (hk : 0 < k) :
    ∃ f, Cone s (-b) f ∧ ∀ t, b < t →
      (t - b) * weight a b k W t = k * W.coeff 4 * t + f (-t) := by
  have hb := ha.trans hab
  have A := Cone.pole (s := s) (-a) (neg_le_neg hab.le)
  have B := Cone.pole (s := s) (-b) le_rfl
  have R := (Cone.constant 1 zero_le_one).add ((Cone.constant _ ha.le).mul A)
  have S := (Cone.constant 1 zero_le_one).add ((Cone.constant _ hb.le).mul B)
  have u := R.mul R
  have v := u.mul S
  have z := ((Cone.constant _ ha.le).mul R).add
    (((Cone.constant _ ha.le).mul u).add ((Cone.constant _ hb.le).mul v))
  have w (i : ℕ) := Cone.constant (s := s) (p := -b) _ (h.coeff i)
  have f₀ := (w 0).mul ((A.mul A).mul B)
  have f₁ := (w 1).mul ((R.mul A).mul B)
  have f₂ := (w 2).mul (u.mul B)
  have f₃ := (w 3).mul v
  have f₄ := (w 4).mul z
  refine ⟨_, (Cone.constant _ hk.le).mul
    (f₀.add (f₁.add (f₂.add (f₃.add f₄)))), ?_⟩
  intro t ht
  rw [weight, eval_eq_sum_range' (show W.natDegree < 5 by exact Nat.lt_succ_of_le h.degree)]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, neg_sub_neg]
  have h₁ := sub_pos.mpr (hab.trans ht)
  have h₂ := sub_pos.mpr ht
  field_simp
  ring

end
end SPR.N9.LastHermite
