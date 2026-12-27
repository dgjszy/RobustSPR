import SPR.N8.Units33.Difference

/-!
# The weighted excess is decreasing up to the last observation
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

variable {u : ℝ} (p : Pivot B u)

include p


variable (hu : B.s < u) (hu₁ : B.U u ≤ 1) (hg : (B.tail u).β ≤ B.U u)

include hu hu₁ hg

theorem weighted {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (t + (B.tail u).τ) * (B.tail u).rate t ≤
      (s + (B.tail u).τ) * (B.tail u).rate s := by
  have hb := (H.tail_bounds p).βp
  have ha := (H.tail_order p).τp
  have ht := hs.trans_le hst
  have he := H.back_mono p |>.monotone hst
  have hc := sub_pos.mpr ((H.cs.trans hu).trans (H.back_pos p hs))
  have hx := sub_pos.mpr ((H.xs.trans hu).trans (H.back_pos p hs))
  have ho := sub_pos.mpr (H.xs.trans hu)
  have hr := sub_pos.mpr H.rξ
  have hξ := sub_pos.mpr H.xs
  have h₁ := sub_nonneg.mpr ((one_le_div hb).mpr hg)
  have h₂ := sub_nonneg.mpr hu₁
  have hp := H.cpos
  rw [H.rate_eq p hu ht, H.rate_eq p hu hs]
  gcongr
  have ht' := sub_pos.mpr ((H.xs.trans hu).trans (H.back_pos p ht))
  exact add_nonneg h₂ (by positivity)

theorem rate_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ (B.tail u).rate t := by
  have hb := (H.tail_bounds p).βp
  have ha := (H.tail_order p).τp
  have hc := sub_pos.mpr ((H.cs.trans hu).trans (H.back_pos p ht))
  have hx := sub_pos.mpr ((H.xs.trans hu).trans (H.back_pos p ht))
  have ho := sub_pos.mpr (H.xs.trans hu)
  have hr := sub_pos.mpr H.rξ
  have hξ := sub_pos.mpr H.xs
  have h₁ := sub_nonneg.mpr ((one_le_div hb).mpr hg)
  have h₂ := sub_nonneg.mpr hu₁
  have hp := H.cpos
  apply nonneg_of_mul_nonneg_right _ (add_pos_of_pos_of_nonneg ht ha)
  rw [H.rate_eq p hu ht]
  exact add_nonneg (mul_nonneg (by positivity) h₁)
    (div_nonneg (mul_nonneg (by positivity) (add_nonneg h₂ (by positivity))) hb.le)

theorem low : (B.tail u).Low := by
  have T := H.tail_valid p
  constructor
  · have h := H.rate_nonneg p hu hu₁ hg T.qp
    rw [Tail33.Frame.rate, le_div_iff₀ T.qp, zero_mul] at h
    exact sub_nonneg.mp h
  · intro t hv ht
    have hp := T.vp.trans_le hv
    have hs := H.weighted p hu hu₁ hg hp ht
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hp T.τp)
    exact le_trans (mul_le_mul_of_nonneg_right (add_le_add_left ht _)
      (H.rate_nonneg p hu hu₁ hg T.qp)) hs
  · exact H.weighted p hu hu₁ hg T.pp T.pq.le

theorem impossible_pivot : False := (H.tail_valid p).no_low (H.low p hu hu₁ hg)

end Valid

end
end SPR.N8.Data33
