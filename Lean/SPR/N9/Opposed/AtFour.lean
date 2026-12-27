import SPR.N9.Opposed.Scalar

/-!
# Chord test at the four endpoint
-/

namespace SPR.N9.Opposed

noncomputable section


namespace Scalar

theorem atFour {n b d : ℝ} (hn : 7 < n) (hl : 5 / 3 < b)
    (hu : b < 4) (hd : 0 < d) :
    0 < raw n b d (4) := by
  let f := fun b ↦ raw n b d (4)
  let t := n - 7
  have ht : 0 < t := sub_pos.mpr hn
  have h₁ : 0 < f (5/3) := by
    apply pos_of_mul_pos_left _ (by norm_num : (0:ℝ) ≤ 72)
    rw [show f (5/3) * 72 =
        840*t^2 + 7764*t + 6095 +
        (432*t^2 + 9504*t + 46914)*d by
      unfold f raw rate level t
      ring]
    positivity
  have h₂ : 0 < f (4) := by
    apply pos_of_mul_pos_left _ (by norm_num : (0:ℝ) ≤ 40)
    rw [show f (4) * 40 =
        1288*t^2 + 16036*t + 40623 +
        (240*t^2 + 5280*t + 22890)*d by
      unfold f raw rate level t
      ring]
    positivity
  have hp : 0 < b := by linarith only [hl]
  have h₃ : 0 ≤ 12*n + 6*d - 3 := by linarith only [hn,hd]
  apply chord f hl hu h₁ h₂ (k := (12*n + 6*d - 3) + (24/5)*(5/3+b+4))
  · have : 0 < n := by linarith only [hn]
    positivity
  unfold f raw rate level
  ring

end Scalar

end
end SPR.N9.Opposed

