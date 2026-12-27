import SPR.N9.Opposed.Scalar

/-!
# Chord test at the medium endpoint
-/

namespace SPR.N9.Opposed

noncomputable section


namespace Scalar

theorem atMedium {n b d : ℝ} (hn : 9 < n) (hl : 2 < b)
    (hu : b < n) (hd : 0 < d) :
    0 < raw n b d (15*b/8 + 29/14 + d) := by
  let f := fun b ↦ raw n b d (15*b/8 + 29/14 + d)
  let t := n - 9
  have ht : 0 < t := sub_pos.mpr hn
  have h₁ : 0 < f (2) := by
    apply pos_of_mul_pos_left _ (by norm_num : (0:ℝ) ≤ 27440)
    rw [show f (2) * 27440 =
        400624*t^2 + 4443950*t + 1280448 +
        (164640*t^2 + 3764768*t + 19163431)*d +
        (164640*t + 1682072)*d^2 +
        (27440)*d^3 by
      unfold f raw rate level t
      ring]
    positivity
  have h₂ : 0 < f (n) := by
    apply pos_of_mul_pos_left _ (by norm_num : (0:ℝ) ≤ 439040)
    rw [show f (n) * 439040 =
        2718275*t^3 + 57504979*t^2 + 324929661*t + 225985965 +
        (10340764*t^2 + 178801784*t + 758953692)*d +
        (4566016*t + 40435584)*d^2 +
        (439040)*d^3 by
      unfold f raw rate level t
      ring]
    positivity
  have hp : 0 < b := by linarith only [hl]
  have h₃ : 0 ≤ 3*n/32 + 3*d/64 + 1509/128 := by linarith only [hn,hd]
  apply chord f hl hu h₁ h₂ (k := (3*n/32 + 3*d/64 + 1509/128) + (3219/1280)*(2+b+n))
  · have : 0 < n := by linarith only [hn]
    positivity
  unfold f raw rate level
  ring

end Scalar

end
end SPR.N9.Opposed

