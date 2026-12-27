import SPR.N9.Opposed.Scalar

/-!
# Chord test at the equal endpoint
-/

namespace SPR.N9.Opposed

noncomputable section


namespace Scalar

theorem atEqual {n b d : ℝ} (hn : 6 < n) (hl : 3 / 2 < b)
    (hu : b < n) (hd : 0 < d) :
    0 < raw n b d (b) := by
  let f := fun b ↦ raw n b d (b)
  let t := n - 6
  have ht : 0 < t := sub_pos.mpr hn
  have h₁ : 0 < f (3/2) := by
    apply pos_of_mul_pos_left _ (by norm_num : (0:ℝ) ≤ 10)
    rw [show f (3/2) * 10 =
        102*t^2 + 930*t + 1385 +
        (60*t^2 + 900*t + 3075)*d by
      unfold f raw rate level t
      ring]
    positivity
  have h₂ : 0 < f (n) := by
    apply pos_of_mul_pos_left _ (by norm_num : (0:ℝ) ≤ 40)
    rw [show f (n) * 40 =
        240*t^3 + 4020*t^2 + 20968*t + 31883 +
        (600*t^2 + 7200*t + 21210)*d by
      unfold f raw rate level t
      ring]
    positivity
  have hp : 0 < b := by linarith only [hl]
  have h₃ : 0 ≤ 2*n/5 + 3*d - 3/2 := by linarith only [hn,hd]
  apply chord f hl hu h₁ h₂ (k := (2*n/5 + 3*d - 3/2) + (12/5)*(3/2+b+n))
  · have : 0 < n := by linarith only [hn]
    positivity
  unfold f raw rate level
  ring

end Scalar

end
end SPR.N9.Opposed

