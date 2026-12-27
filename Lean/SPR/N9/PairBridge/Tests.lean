import SPR.N9.PairBridge.Motion

/-!
# Four endpoint comparisons imply a bound for every admissible gain
-/
namespace SPR.N9.PairBridge
noncomputable section

open SecPair PairJet TwinFee RightEven RightPair

namespace Desk
variable (P : Frame)

/-- Two candidate gains for each endpoint of the Newton budget. -/
structure Tests (F τ : ℝ) : Prop where
  left : value P 1 τ ≤ fee₀ P
  right : value P (1 + max P.i (k P) / P.V) τ ≤ fee₁ P + k P * t P / P.q^2
  top : value P F τ ≤ fee₀ P
  far : value P F τ ≤ fee₁ P + k P * t P / P.q^2

theorem mixed {F τ G β x : ℝ} (h : Tests P F τ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hβ : x * k P ≤ β) (hi : β ≤ P.i)
    (hg : 1 + P.i / P.V ≤ G) (hf : G ≤ F) :
    unit P * value P G (τ + β / P.q^2) ≤ P.cost x := by
  have ip := (P.low.trans P.αi).le
  have h₁ := mix ip hx hu (hβ.trans hi) P.Vp hg hf h.left h.right h.top h.far
  rw [← scale]
  apply mul_le_mul_of_nonneg_left _ (unit_pos P).le
  have hp := (mul_nonneg hx (kp P).le).trans hβ
  have ho : 1 ≤ G := le_trans (le_add_of_nonneg_right
    (div_nonneg ip P.Vp.le)) hg
  have ht := mul_le_mul_of_nonneg_right
    (hβ.trans (le_mul_of_one_le_left hp ho))
    (div_nonneg (tn P) (sq_nonneg P.q))
  refine le_trans ?_ h₁
  unfold value
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

end Desk

end
end SPR.N9.PairBridge
