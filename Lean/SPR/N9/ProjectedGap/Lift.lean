import SPR.N9.GapCost.Eliminate

/-!
# A larger effective last distance, with the same first contact as origin
-/
namespace SPR.N9.ProjectedGap
noncomputable section

variable {I V D X Q G T H Y S : ℝ}

/-- G is the product of the four early ratios, Q the last distance. -/
def reach (G Q X : ℝ) := Q * X / (Q - G * (Q - X))

theorem lift (hi : 0 < I) (hiv : I < V) (hv : V < D) (hd : D < X) (hx : X < Q)
    (hg : 1 < G) (hh : G * (Q - X) * D * (X - I) < Q * I * (X - D)) :
    0 < Q - G * (Q - X) ∧ Q < reach G Q X ∧
      reach G Q X * (D - V) < D * (X - V) := by
  have h₁ := hi.trans hiv
  have h₂ := h₁.trans hv
  have h₃ := h₂.trans hd
  have h₄ := h₃.trans hx
  have hm : Q * X * (D - I) < (Q - G * (Q - X)) * (D * (X - I)) := by
    linarith only [hh]
  have ht := pos_of_mul_pos_left (lt_trans
    (mul_pos (mul_pos h₄ h₃) (sub_pos.mpr (hiv.trans hv))) hm)
    (mul_pos h₂ (sub_pos.mpr (hiv.trans (hv.trans hd)))).le
  have hz : Q < reach G Q X := by
    rw [reach, lt_div_iff₀ ht]
    have he := mul_lt_mul_of_pos_right hg (sub_pos.mpr hx)
    exact mul_lt_mul_of_pos_left (by linarith only [he]) h₄
  refine ⟨ht, hz,?_⟩
  have he : reach G Q X * (D - I) < D * (X - I) := by
    rw [reach, div_mul_eq_mul_div, div_lt_iff₀ ht, mul_comm _ (Q - _)]
    exact hm
  linarith only [he, mul_pos (sub_pos.mpr (hd.trans (hx.trans hz))) (sub_pos.mpr hiv)]

theorem boost (hv : 0 < V) (hd : V < D) (hx : D < X) (hy : X < Y)
    (he : T * (D - V) < D * (X - V)) :
    (T - D) * (D - V) < D * (Y - D) ∧ T * Y * (D - V) < X * D * (Y - V) := by
  have hd₀ := hv.trans hd
  constructor
  · linarith only [he, mul_lt_mul_of_pos_left hy hd₀]
  · linarith only [mul_lt_mul_of_pos_right he (hv.trans (hd.trans (hx.trans hy))),
      mul_pos (mul_pos hd₀ hv) (sub_pos.mpr hy)]

end
end SPR.N9.ProjectedGap
