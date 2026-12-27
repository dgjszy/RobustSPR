import SPR.N9.PairBridge.Charge

/-!
# Two ways to pay the common normalized charge
-/
namespace SPR.N9.PairBridge
noncomputable section

open SecPair PairJet TwinFee RightEven RightPair

namespace Desk

variable {P : Frame} {F τ G β x : ℝ}

/-- When the fees dominate all physical gains, no extrapolation in the
weight is needed. In particular the auxiliary gain 1 + k/V may exceed F. -/
def Cover (P : Frame) (F τ : ℝ) : Prop :=
  Tests P F τ ∨ (F ≤ fee₀ P ∧ F ≤ fee₁ P)

theorem Cover.pays (h : Cover P F τ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hβ : x * k P ≤ β) (hi : β ≤ P.i)
    (hg : 1 + P.i / P.V ≤ G) (hf : G ≤ F) (ht : 0 ≤ τ) :
    unit P * value P G (τ + β / P.q^2) ≤ P.cost x := by
  rcases h with h | ⟨h₀,h₁⟩
  · exact mixed P h hx hu hβ hi hg hf
  have hp := (mul_nonneg hx (kp P).le).trans hβ
  have ho : 1 ≤ G := le_trans (le_add_of_nonneg_right
    (div_nonneg (P.low.trans P.αi).le P.Vp.le)) hg
  have hz : value P G (τ + β / P.q^2) ≤ G := by
    unfold value
    linarith only [mul_nonneg (zero_le_one.trans ho)
      (mul_nonneg (add_nonneg ht (div_nonneg hp (sq_nonneg P.q))) (tn P)),
      mul_le_mul_of_nonneg_right ho (zn P)]
  rw [← scale]
  apply mul_le_mul_of_nonneg_left _ (unit_pos P).le
  linarith only [hz,hf,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₁ hx]

end Desk

end
end SPR.N9.PairBridge
