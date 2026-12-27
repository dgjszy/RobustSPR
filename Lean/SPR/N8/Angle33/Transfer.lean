import SPR.N8.Angle33.Decrease

/-!
# The physical secant implies the comparison at every admissible pivot
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

variable {u : ℝ} (p : Pivot B u)

include p

theorem weight_eq (t : ℝ) :
    (B.tail u).weight (B.atCoord u t) = t / (t - u) := by
  change ((t - u) / B.scale u + u / B.scale u) / ((t - u) / B.scale u) = _
  rw [← add_div, sub_add_cancel, div_div_div_cancel_right₀ (H.scale_pos p).ne']

theorem tilt_eq {t : ℝ} (ht : B.A < t) :
    (B.tail u).tilt (B.atCoord u t) =
    B.turn u t * (B.W u / B.G) + (B.tail u).weight (B.atCoord u t) * (B.W u / B.G - 1) := by
  rw [Tail33.Frame.tilt, H.tail_χ p, H.tail_f p ht, H.weight_eq p t, Frame.turn]
  ring

theorem tail_high {t : ℝ} (ht : B.i ≤ t) (hg : B.G ≤ B.W u) :
    1 < (B.tail u).χ (B.atCoord u t) := by
  have h := H.high_of_cross (H.cross_i.trans_le ht)
  rw [H.tail_χ p]
  exact h.trans_le (le_mul_of_one_le_right (one_pos.trans h).le
    ((one_le_div H.Gp).mpr hg))

theorem tail_steep (hg : B.G ≤ B.W u) (he : B.turn u B.q ≤ B.turn u B.p) :
    (B.tail u).Steep := by
  have ha := H.Ax.trans H.xp'
  have hb := H.Ax.trans H.xq
  refine ⟨one_pos.trans (H.tail_high p (H.iA.trans ha).le hg),
    one_pos.trans (H.tail_high p (H.iA.trans hb).le hg), ?_⟩
  change (B.tail u).tilt (B.atCoord u B.q) ≤ (B.tail u).tilt (B.atCoord u B.p)
  rw [H.tilt_eq p ha, H.tilt_eq p hb]
  have h := (one_le_div H.Gp).mpr hg
  exact add_le_add (mul_le_mul_of_nonneg_right he (one_pos.trans_le h).le)
    (mul_le_mul_of_nonneg_right (H.tail_valid p).weights (sub_nonneg.mpr h))

theorem force_short (hg : B.G ≤ B.W u) (he : B.turn u B.q ≤ B.turn u B.p) :
    (B.tail u).C < 1 := by
  have h := H.tail_high p H.ix.le hg
  rw [H.coord_one p] at h
  exact (H.tail_valid p).short (H.tail_steep p hg he) (H.tail_high p H.iv.le hg).le
    h.le (H.tail_high p (H.ix.trans H.xy).le hg).le

theorem gain_long (hu : B.π ≤ u) (hl : B.x - u ≤ B.δ - B.x) : B.W u < B.G := by
  by_contra! hg
  have hc := H.force_short p hg (H.turn_le p hu (H.Ax.trans H.xp')
    (H.pN.trans (H.Nd.trans H.dq)).le)
  change (B.δ - u) / B.scale u - 1 < 1 at hc
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (H.scale_pos p)] at hc
  unfold Frame.scale at hc
  linarith only [hl, hc]

end Valid

end
end SPR.N8.Data33
