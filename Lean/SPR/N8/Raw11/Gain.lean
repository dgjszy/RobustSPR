import SPR.N8.Raw11.Normalize

/-!
# The early alternatives implied by the original readings
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem initial_valid (h : First B) : Head11Gain.Valid B.initial := by
  have hs := H.sp
  obtain ⟨hr, ha, _⟩ := H.weak_distances h
  refine ⟨div_pos H.ap hs, div_lt_div_of_pos_right H.aη hs, div_lt_div_of_pos_right h.eb hs,
    div_lt_div_of_pos_right h.bc hs, (div_lt_one hs).mpr H.cs, div_lt_div_of_pos_right H.cp hs,
    div_lt_div_of_pos_right H.ex hs, div_lt_div_of_pos_right H.xp hs, ?_,
    (one_lt_div hs).mpr H.si, div_lt_div_of_pos_right H.in' hs, div_pos H.rp H.ap, ?_,
    H.beta_pos, ?_, ?_, ?_, H.initial_price h, H.initial_gain h, H.initial_distance⟩
  · simp only [Frame.initial, ← add_div]
    exact div_lt_div_of_pos_right ((add_lt_add_left H.ar B.π).trans H.sum_lt) hs
  · change 2 * (B.r / B.a) < 1
    rw [← mul_div_assoc, div_lt_one H.ap]
    exact hr
  · rw [H.initial_r]
    simp only [Frame.initial]
    field_simp
    linarith only [ha]
  · change B.initial.J (B.b / B.s) < B.initial.J (B.a / B.s)
    rw [H.initial_J, H.initial_J]
    exact div_lt_div_of_pos_right (H.J_mono h) hs
  · rw [H.initial_r]
    simp only [Frame.initial]
    field_simp
    linarith only [H.s_cap]

theorem late_pi (h : First B) : B.s < B.π := by
  by_contra! he
  have hg : B.G / B.W B.ξ < 1 := (H.initial_valid h).beta_lt
  exact hg.not_ge ((one_lt_div (H.W_pos H.ξi.le)).mpr (H.gain_ξ he)).le

theorem beta_seven (h : First B) : (B.tail B.ξ).β < 7 / 10 :=
  (H.initial_valid h).seven ((one_lt_div H.sp).mpr (H.late_pi h))

theorem small_distance (h : First B) (hc : B.c ≤ B.ξ) : B.i - B.c < B.n - B.i := by
  have he := (H.initial_valid h).long_span (div_le_div_of_nonneg_right hc H.sp.le)
    ((one_lt_div H.sp).mpr (H.late_pi h))
  simp only [Frame.initial, ← sub_div] at he
  exact (div_lt_div_iff_of_pos_right H.sp).mp he

end Valid

end
end SPR.N8.Data33
