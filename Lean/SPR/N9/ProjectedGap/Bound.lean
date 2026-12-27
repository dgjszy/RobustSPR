import SPR.N9.ProjectedGap.Lift

/-!
# Two simultaneous bounds before inserting any endpoint roots
-/
namespace SPR.N9.ProjectedGap
noncomputable section

variable {X Q G U W q : ℝ}

/-- A lower bound on the last pin gives both a larger distance and
an upper limit on the second true upper odd root. -/
theorem relax_head (hx : 0 < X) (hq : X < q) (hl : q ≤ Q)
    (hu : 1 < U) (hw : 1 < W) (hg : U * W < G)
    (hc : 0 < Q - G * (Q - X)) :
    U * (W * (q - X)) < q ∧ 0 < q - W * (q - X) ∧ q < reach W q X ∧
      reach W q X < reach G Q X := by
  have hp := hx.trans hq
  have hp' := hp.trans_le hl
  have hv := zero_lt_one.trans hw
  have he := sub_pos.mpr hq
  have hm := mul_pos hv he
  have hk := mul_lt_mul_of_pos_right hu hm
  rw [one_mul] at hk
  have H : (U * (W * (q - X))) * Q < G * (Q - X) * q := by
    have h₀ := mul_lt_mul_of_pos_right hg (mul_pos he hp')
    have h₁ := mul_nonneg (mul_pos ((one_lt_mul_of_lt_of_le hu hw.le).trans hg
      |> zero_lt_one.trans) hx).le (sub_nonneg.mpr hl)
    linarith only [h₀, h₁]
  have ha : U * (W * (q - X)) < q := by
    apply lt_of_mul_lt_mul_right _ hp'.le
    linarith only [H, mul_pos hc hp]
  have hb := sub_pos.mpr (hk.trans ha)
  refine ⟨ha, hb,?_,?_⟩
  · rw [reach, lt_div_iff₀ hb]
    exact mul_lt_mul_of_pos_left (by linarith only [mul_lt_mul_of_pos_right hw he]) hp
  rw [reach, reach, div_lt_div_iff₀ hb hc]
  linarith only [mul_lt_mul_of_pos_right ((mul_lt_mul_of_pos_right hk hp').trans H) hx]

theorem roots {a b c p r e : ℝ} (ha : 0 < a) (ha' : a < r) (hr : r < e)
    (hb : 0 < b) (hc : b < c) (hp : c < p) :
    1 < e / a ∧ 1 < (c / b) ^ 2 ∧
    e / a * (c / b) ^ 2 < e / a * (p / b) * (r / a * (c / b)) := by
  have he := (one_lt_div ha).mpr (ha'.trans hr)
  have hs := (one_lt_div hb).mpr hc
  have hh := zero_lt_one.trans he
  have hv := zero_lt_one.trans hs
  have hu := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hp hb) hh
  have hk := lt_mul_of_one_lt_left hv ((one_lt_div ha).mpr ha')
  refine ⟨he,?_,?_⟩
  · rw [sq]
    exact one_lt_mul_of_lt_of_le hs hs.le
  rw [sq,← mul_assoc]
  exact mul_lt_mul hu hk.le hv ((mul_pos hh hv).trans hu).le

end
end SPR.N9.ProjectedGap
