import SPR.N8.Dyadic.Products

/-!
# Certified square-root estimates using integer quotients
-/

namespace SPR.N8.Dyadic

noncomputable section

theorem floor_sq (a : ℕ) : val (root a)^2 ≤ val a := by
  rw [sq]
  exact (mul_le_mul (vle.mpr (min_le_right _ _)) (vle.mpr (min_le_left _ _))
    (nn _) (nn _)).trans (floor_div a (guess a))

theorem ceil_sq (a : ℕ) : val a ≤ val (topRoot a)^2 := by
  rw [sq]
  exact (ceil_div a (show 0 < guess a from Nat.succ_pos _)).trans
    (mul_le_mul (vle.mpr (le_max_right _ _)) (vle.mpr (le_max_left _ _)) (nn _) (nn _))

variable {a : ℕ} {x : ℝ}

theorem Lo.sqrt (h : Lo a x) : Lo (root a) (Real.sqrt x) :=
  Real.le_sqrt_of_sq_le ((floor_sq a).trans h.le)

theorem Hi.sqrt (h : Hi a x) : Hi (topRoot a) (Real.sqrt x) :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff).mpr ⟨Dyadic.nn _, h.le.trans (ceil_sq a)⟩⟩

theorem Lo.square (h : Lo a x) : Lo (down a a) (x^2) := by
  rw [sq]
  exact h.mul h

theorem Hi.square (h : Hi a x) : Hi (high a a) (x^2) := by
  rw [sq]
  exact h.mul h

end
end SPR.N8.Dyadic
