import SPR.N9.FreeRows.Angle

/-!
# The first late price keeps the slack of the even terminal coefficient
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def ζ := (V.Ω - V.δ) / V.Ω
def ceiling := 1 - V.m * V.ζ / (V.δ - V.v)

theorem vN : V.v < V.N := V.v1.trans V.oneN
theorem vδ : V.v < V.δ := V.vN.trans V.Nδ
theorem vΩ : V.v < V.Ω := V.vδ.trans V.δΩ
theorem ζp : 0 < V.ζ := div_pos (sub_pos.mpr V.δΩ) V.Ωp

theorem discount {t : ℝ} (ht : 0 ≤ t) : V.Ω - t ≤ V.e * (V.O - t) := by
  unfold Ω
  linarith only [mul_le_mul_of_nonneg_right V.at_most ht]

private theorem first_gain :
    1 + V.v * V.ζ / (V.δ - V.v) < V.N * (V.e * (V.O - V.v)) / (V.Ω * (V.N - V.v)) := by
  have h₁ := sub_pos.mpr V.vδ
  have h₂ := sub_pos.mpr V.vN
  have ho := V.Ωp
  have hep := V.ep
  have hop := V.Op
  have h₃ := sub_pos.mpr V.vΩ
  have hv := V.vp
  have hn := V.Np
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (V.discount hv.le) hn.le) (mul_pos ho h₂).le)
  unfold ζ
  field_simp
  linarith only [mul_pos (mul_pos hv (sub_pos.mpr V.Nδ)) h₃]

theorem m_upper (H : V.Low) : V.M V.v < V.ceiling := by
  have hx := H.bound (by simp : V.v ∈ [V.v,1,V.y,V.p]) V.vp
  have ha := sub_pos.mpr V.Av
  have hn := sub_pos.mpr V.vN
  have hv := V.vp
  have ho := V.Ωp
  have hep := V.ep
  have hop := V.Op
  have hy := (V.v1.trans V.nY)
  have hz := V.ζp
  have hd := sub_pos.mpr V.vδ
  have he := sub_pos.mpr hy
  have hq := sub_pos.mpr (V.iA.trans V.Av)
  have hp : 1 < V.χ V.v * ((V.v - V.i) / (V.v - V.A)) :=
    one_lt_mul_of_le_of_lt hx ((one_lt_div ha).mpr (sub_lt_sub_left V.iA _))
  have h : (V.Y - V.v) * (1 + V.v * V.ζ / (V.δ - V.v)) < V.N / V.Ω * V.J V.v := by
    apply (mul_lt_mul_of_pos_left V.first_gain he).trans
    refine lt_of_lt_of_eq (lt_mul_of_one_lt_left
      (by have := (sub_pos.mpr V.vΩ).trans_le (V.discount hv.le); have := V.Np; positivity)
      hp) ?_
    field_simp
    linear_combination -V.N * V.row_v
  rw [M,ceiling,div_lt_iff₀ hv]
  have hz' : 0 < V.v * V.ζ / (V.δ - V.v) := by positivity
  unfold m
  linear_combination h + mul_pos (sub_pos.mpr V.nY) hz'


end SPR.N9.FreeRate.View
end
