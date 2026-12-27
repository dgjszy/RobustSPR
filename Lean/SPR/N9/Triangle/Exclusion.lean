import SPR.N9.Triangle.Geometry

/-!
# An obstruction on the unit low-root interval

This lemma uses the first position only through a convex quadratic
bound. The second position and both middle positions are eliminated.
-/

noncomputable section
namespace SPR.N9.Triangle

variable {R P η e N g H r c s : ℝ}

theorem rate_eq {w : Bool} (hr : R < P) (hw : region w R P) :
    rate w R P ((P - e) / (P - R)) = cost R P e := by
  have hs := sub_pos.mpr hr
  unfold rate cost credit
  rw [mul_sub,mul_div_cancel₀ _ hs.ne']
  cases w
  · have hh : 1 ≤ P + 2 * R := hw
    rw [min_eq_right (by linarith)]
    simp only [Bool.false_eq_true,if_false]
    ring
  · have hh : P + 2 * R ≤ 1 := hw
    rw [min_eq_left (by linarith)]
    simp only [if_true]
    ring

theorem exclusion (h : Geometry R P η e N g H) (hr : 0 < r) (hr' : r < R)
    (hc : R < c) (hc' : c < P) (hs : P < s) (hz : s < 1)
    (hg : g * (1 - c) * (1 - e) = (1 - r) * (1 - s))
    (h₀ : min 1 H * c * R < r * s)
    (h₂ : H * (c - R) * R < (P - R) * s * (R - r))
    (h₃ : (2 * P - c - e) * (1 - e) < (1 - r) * (P - R) * (s - e)) : False := by
  obtain ⟨w,hw⟩ : ∃ w, region w R P := by
    rcases le_total (P + 2 * R) 1 with h₁ | h₁
    · exact ⟨true,h₁⟩
    · exact ⟨false,h₁⟩
  have hd := sub_pos.mpr h.rp
  have he := sub_pos.mpr (h.upper.trans (hs.trans hz))
  let B := (P - e) / (P - R)
  let U := (c - R) / (P - R)
  have hb : 0 < B := div_pos (sub_pos.mpr h.upper) hd
  have hu : B < 1 := (div_lt_one hd).mpr (sub_lt_sub_left (h.low.trans h.high) _)
  have hv : B + r + (1 - c) * g < U := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hd he).le
    have hB : B * (P - R) = P - e := div_mul_cancel₀ _ hd.ne'
    have hU : U * (P - R) = c - R := div_mul_cancel₀ _ hd.ne'
    linarith only [h₃,congrArg (fun v : ℝ => v * (1 - e)) hB,
      congrArg (fun v : ℝ => v * (1 - e)) hU,congrArg (fun v : ℝ => v * (P - R)) hg]
  have h₁ : R + (P - R) * B ≤ c := by
    have hh : B < U := by
      linarith only [hv,hr,mul_pos (sub_pos.mpr (hc'.trans (hs.trans hz))) h.price_pos]
    have hU : (P - R) * U = c - R := mul_div_cancel₀ _ hd.ne'
    linarith only [hU,mul_lt_mul_of_pos_left hh hd]
  have hE : rate w R P B = cost R P e := rate_eq h.rp hw
  have hh := hE.le.trans h.pay
  have hf := h.product w hw
  have hb' := min_le_min le_rfl hh (a := (1:ℝ))
  have hm := (mul_le_mul_of_nonneg_right hb' (h.pos.trans hc).le)
  have ha := (mul_le_mul_of_nonneg_right hm h.pos.le).trans_lt h₀
  refine obstruction h.pos h.rp h.span hw hb.le hu h₁ hc'.le hr (hr'.trans (h.rp.trans hs))
    hz (h.positive.trans_eq hE.symm) ?_ hh ?_ ?_ ha ?_ hv
  · unfold loss
    have hp := h.pos.trans h.rp
    split
    · exact h.deficit.le
    · exact (div_pos (mul_pos hp (sub_pos.mpr (hs.trans hz))) (sub_pos.mpr h.unit)).le
  · rw [hE]
    exact hf.1
  · linarith only [hg,mul_le_mul_of_nonneg_right hf.2
      (sub_pos.mpr (hc'.trans (hs.trans hz))).le]
  · apply lt_of_mul_lt_mul_right _ (mul_pos hd h.pos).le
    have hU : U * (P - R) = c - R := div_mul_cancel₀ _ hd.ne'
    linarith only [h₂,mul_lt_mul_of_pos_right ha hd,congrArg (fun v : ℝ => H * v * R) hU]

end SPR.N9.Triangle
end
