import SPR.N8.Exposure33.Angle

/-!
# Order of the angle when the first two poles are close to s
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem pair_decreasing {a b u t : ℝ} (ha : B.ρ < a) (ha' : a < B.π) (hb : b < B.π)
    (e : ∀ y, (y - B.c) * (y - B.ξ) = (y - a) * (y - b)) (hu : B.n ≤ u) (h : u ≤ t)
    (he : B.π * (B.π - b) < (B.n - B.π) ^ 2) : B.φ t ≤ B.φ u := by
  have hn := H.An.trans_le hu
  have hi := H.pi.trans (H.iA.trans hn)
  have hc := sub_pos.mpr (H.cross_i.trans H.iA)
  have hd := sub_pos.mpr hn
  have hf := sub_pos.mpr (ha'.trans hi)
  have hg := sub_pos.mpr (hn.trans_le h)
  have hj := sub_pos.mpr ((ha'.trans hi).trans_le h)
  have hr := sub_pos.mpr ha
  have hm := H.Mpos
  rw [H.pair_angle ha' hb e hn, H.pair_angle ha' hb e (hn.trans_le h)]
  apply add_le_add (H.phi_mono hn h)
  refine mul_le_mul ?_ (H.pair_mono hb hu h he) ?_ ?_
  · unfold Frame.pairWeight
    gcongr
  · exact (div_pos (sub_pos.mpr (hi.trans_le h)) (mul_pos (H.np.trans_le (hu.trans h))
      (sub_pos.mpr ((hb.trans hi).trans_le h)))).le
  · unfold Frame.pairWeight
    positivity

theorem dense_angle (he : B.π ≤ B.s) (hl : 3 * B.s < 2 * (B.c + B.ξ))
    {u t : ℝ} (hu : B.n ≤ u) (h : u ≤ t) : B.φ t ≤ B.φ u := by
  have hd := H.dense he hl
  rcases le_total B.c B.ξ with h₁|h₁
  · rw [max_eq_right h₁] at hd
    exact H.pair_decreasing H.rc H.cp H.xp (fun _ => rfl) hu h hd
  · rw [max_eq_left h₁] at hd
    exact H.pair_decreasing (H.re.trans H.ex) H.xp H.cp (fun _ => mul_comm _ _) hu h hd

end Valid

end
end SPR.N8.Data33
