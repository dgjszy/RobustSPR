import SPR.N9.Opposed.Scalar

/-!
# Chord test at the low endpoint
-/

namespace SPR.N9.Opposed

noncomputable section


namespace Scalar

theorem atLow {n b d : ℝ} (hn : 6 < n) (hl : 3 / 2 < b)
    (hu : b < n) (hd : 0 < d) :
    0 < raw n b d (13*b/20 - 1) + bonus n b d := by
  let f := fun b ↦ raw n b d (13*b/20 - 1) + bonus n b d
  let t := n - 6
  have ht : 0 < t := sub_pos.mpr hn
  have h₁ : 0 < f (3/2) := by
    apply pos_of_mul_pos_left _ (by norm_num : (0:ℝ) ≤ 32000)
    rw [show f (3/2) * 32000 =
        326400*t^2 + 2436360*t + 1051463 +
        (192000*t^2 + 2294400*t + 6122460)*d by
      unfold f raw bonus rate level t
      ring]
    positivity
  have h₂ : 0 < f (n) := by
    apply pos_of_mul_pos_left _ (by norm_num : (0:ℝ) ≤ 4000)
    rw [show f (n) * 4000 =
        25659*t^3 + 355187*t^2 + 1388472*t + 980944 +
        (42270*t^2 + 431640*t + 1047120)*d by
      unfold f raw bonus rate level t
      ring]
    positivity
  have hp : 0 < b := by linarith only [hl]
  have h₃ : 0 ≤ 19*n/200 + 1293*d/400 + 127/32 := by linarith only [hn,hd]
  apply chord f hl hu h₁ h₂ (k := (19*n/200 + 1293*d/400 + 127/32) + (9161/4000)*(3/2+b+n))
  · have : 0 < n := by linarith only [hn]
    positivity
  unfold f raw bonus rate level
  ring

end Scalar

end
end SPR.N9.Opposed

