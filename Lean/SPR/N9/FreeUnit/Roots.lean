import SPR.N9.FreeUnit.Window

/-!
# The true second band at the same two debits
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem mass_limit : 2 * V.π < 5 * (1 - V.μ) * V.i := by
  have := V.pos
  unfold π i loc μ
  field_simp
  exact V.src.mass_limit

theorem mass_full : V.μ * (2 * V.c + V.η + 2 * V.c * V.η / V.q) < V.c + V.Δ := by
  have h := V.src.mass_full
  have := V.pos
  have := sub_pos.mpr V.src.zq
  unfold μ c η q loc Δ
  field_simp at h ⊢
  linarith only [h]

theorem mass_slope :
    V.μ * (2 * V.c + V.η + 2 * V.c * V.η / V.q) * V.i < V.c * V.i + V.ξ * (V.i - V.c) := by
  have h := V.src.mass_slope
  have := V.pos
  have := sub_pos.mpr V.src.zq
  unfold μ c η q i ξ loc
  field_simp at h ⊢
  linarith only [h]

theorem mass_delta :
    (2 * V.μ - 1) * V.c + V.μ * V.η < V.Δ := by
  have hp := mul_pos V.μp (div_pos (mul_pos (mul_pos
    (by norm_num : (0:ℝ)<2) V.cp) V.ηp) V.qp)
  linarith only [V.mass_full,hp]

theorem root_disc (h : 1 ≤ 2 * V.μ) :
    4 * (2 * V.μ - 1) * (V.π - V.c) < (1 - V.μ) ^ 2 * (V.c - (V.π - V.c)) := by
  obtain ⟨hu,hd⟩ := V.src.root_disc h
  have hc := sub_pos.mpr V.src.zc
  have he := mul_lt_mul_of_pos_left
    (sub_lt_self (V.src.c - V.src.z) (sub_pos.mpr V.src.cπ)) (sub_pos.mpr hu)
  have hh := mul_lt_mul_of_pos_left he (pow_pos (sub_pos.mpr V.src.earlyMass_lt) 2)
  rw [π,c,V.dist,loc,μ]
  have := V.pos
  field_simp
  apply lt_of_mul_lt_mul_right _ hc.le
  linarith only [hd,hh]

theorem disc_bound (h : 1 ≤ 2 * V.μ) :
    (4 * (2 * V.μ - 1) + 2 * (1 - V.μ) ^ 2) * (V.π - V.c) < (1 - V.μ) ^ 2 * V.π := by
  linarith only [V.root_disc h]


end SPR.N9.FreeUnit.Chart
end
