import SPR.N9.Opposed.Scalar

/-!
# Chord test at the far endpoint
-/

namespace SPR.N9.Opposed

noncomputable section


namespace Scalar

theorem atFar {n b d : ℝ} (hn : 14 < n) (hl : 3 / 2 < b)
    (hu : b < n) (hd : 0 < d) :
    0 < raw n b d (2*b + 15/7 + d) := by
  let f := fun b ↦ raw n b d (2*b + 15/7 + d)
  let t := n - 14
  have ht : 0 < t := sub_pos.mpr hn
  have h₁ : 0 < f (3/2) := by
    apply pos_of_mul_pos_left _ (by norm_num : (0:ℝ) ≤ 13720)
    rw [show f (3/2) * 13720 =
        139944*t^2 + 2542596*t + 5503145 +
        (82320*t^2 + 2584848*t + 19365234)*d +
        (82320*t + 1222452)*d^2 +
        (13720)*d^3 by
      unfold f raw rate level t
      ring]
    positivity
  have h₂ : 0 < f (n) := by
    apply pos_of_mul_pos_left _ (by norm_num : (0:ℝ) ≤ 13720)
    rw [show f (n) * 13720 =
        65856*t^3 + 2142672*t^2 + 19598152*t + 34396345 +
        (318304*t^2 + 8653792*t + 58354534)*d +
        (142688*t + 1977052)*d^2 +
        (13720)*d^3 by
      unfold f raw rate level t
      ring]
    positivity
  have hp : 0 < b := by linarith only [hl]
  have h₃ : 0 ≤ 4*n/5 + 2*d/5 + 117/7 := by linarith only [hn,hd]
  apply chord f hl hu h₁ h₂ (k := (4*n/5 + 2*d/5 + 117/7) + (16/5)*(3/2+b+n))
  · have : 0 < n := by linarith only [hn]
    positivity
  unfold f raw rate level
  ring

end Scalar

end
end SPR.N9.Opposed

