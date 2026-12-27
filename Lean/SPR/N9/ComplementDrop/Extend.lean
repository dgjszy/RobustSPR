import SPR.N9.SlopeDrop.Ladder

/-!
# Attaching another interval to an interlaced group

A single interval preserving the ratio and the total length has
smaller reciprocal length by the strict two-by-two determinant.
-/
namespace SPR.N9.SlopeDrop.Group
noncomputable section

variable {x D M N g : ℝ} (a : Group x D M N)
include a

/-- Place an effective single interval below x. -/
theorem compress :
    ∃ u v : ℝ, 0 < v ∧ v < u ∧ u < x ∧ u / v = D ∧
      u - v = N ∧ 1 / v - 1 / u < M := by
  let v := N / (D - 1)
  have hm := sub_pos.mpr a.more
  have hd := zero_lt_one.trans a.more
  have hv : 0 < v := div_pos a.last hm
  have he : D * v - v = N := by
    rw [← sub_one_mul,show v = N / (D - 1) from rfl,mul_div_cancel₀ _ hm.ne']
  refine ⟨D * v,v,hv,lt_mul_of_one_lt_left hv a.more,?_,mul_div_cancel_right₀ _ hv.ne',he,?_⟩
  · rw [show v = N / (D - 1) from rfl,← mul_div_assoc,div_lt_iff₀ hm]
    linarith only [a.right]
  have hh := a.last
  dsimp only [v]
  field_simp
  linarith only [a.strict]

theorem extend (hg : x < g) :
    Group g (g / x * D) (1 / x - 1 / g + M) (g - x + N) := by
  obtain ⟨u,v,hv,hu,hx,he,hn,hm⟩ := a.compress
  have hp := (hv.trans hu).trans hx
  have h := ladder_closed hv hu hx hg le_rfl
  rw [← div_mul_div_comm,he,hn] at h
  have hc := add_lt_add_right hm (1 / x - 1 / g)
  have hd := zero_lt_one.trans h.more
  refine ⟨h.more,h.first.trans hc,h.last,?_,h.right,?_⟩
  · exact h.left.trans (add_lt_add_right (mul_lt_mul_of_pos_left hc (hp.trans hg)) _)
  exact h.strict.trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc hd) h.last)

end
end SPR.N9.SlopeDrop.Group
