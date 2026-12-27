import SPR.N9.FreeRows.Even

/-!
# Retain the distance from the leading odd root in the terminal amplitude
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem scaled_surplus :
    3 * (V.unit * V.raw) ^ 2 * (V.Ω - (V.δ + (V.γ - V.Y))) <
    (3 * (V.unit * V.raw) + V.Y) * (V.γ * V.δ - V.Y * V.Ω) := by
  apply lt_of_mul_lt_mul_left _ V.EA.gp.le
  rw [mul_left_comm V.EA.g (3 * (V.unit * V.raw) ^ 2),
    mul_left_comm V.EA.g (3 * (V.unit * V.raw) + V.Y),
    mul_sub V.EA.g V.Ω,mul_sub V.EA.g (V.γ * V.δ),
    mul_left_comm V.EA.g V.Y,V.scaled_Ω,V.Y_eq,V.γ_eq,V.δ_eq]
  convert mul_lt_mul_of_pos_left (FreeRows.surplus_bound V.EA V.raw_pos.le V.raw_i)
    (pow_pos V.up 3) using 1 <;> ring

/-- Effective extra distance. -/
def extra (a b : ℝ) := 3 * a ^ 2 / (3 * a + b)

theorem nY : 1 < V.Y := V.oneK.trans V.kY
theorem δ1 : 1 < V.δ := V.oneN.trans V.Nδ

private theorem extra_bound {a b c : ℝ} (ha : 0 < a) (hb : a ≤ b) (hc : 1 < c) :
    1 + extra a 1 ≤ c + extra b c := by
  have hp := ha.trans_le hb
  have hh := one_pos.trans hc
  have h₀ : extra a 1 ≤ extra b 1 := by
    rw [extra,extra,div_le_div_iff₀ (by positivity) (by positivity),← sub_nonneg]
    have h : 0 ≤ 3 * (b - a) * (a + b + 3 * a * b) := by
      have := sub_nonneg.mpr hb
      positivity
    convert h using 1
    ring
  refine (add_le_add le_rfl h₀).trans ?_
  unfold extra
  field_simp
  obtain ⟨z,hz,rfl⟩ := exists_pos_add_of_lt' hc
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem Ω_limit :
    V.Ω < V.δ + (V.n - 1) * (1 + (V.δ - 1) / (1 + extra V.τ 1)) := by
  let a := V.unit * V.raw
  have ha := mul_pos V.up V.raw_pos
  have hy := V.Yp
  have he : extra a V.Y * (V.Ω - (V.δ + (V.γ - V.Y))) < V.γ * V.δ - V.Y * V.Ω := by
    unfold extra
    rw [div_mul_eq_mul_div, div_lt_iff₀ (show 0 < 3 * a + V.Y from add_pos
      (mul_pos (by norm_num) ha) hy),mul_comm _ (3 * a + V.Y)]
    exact V.scaled_surplus
  have ex := extra_bound V.τp V.τ_le V.nY
  have ht := V.τp
  have hf : 0 < 1 + extra V.τ 1 := by unfold extra; positivity
  have hs := hf.trans_le ex
  have hγ := sub_pos.mpr V.Yγ
  have hδ := sub_pos.mpr V.δ1
  have h0 : V.Ω < V.δ + (V.γ - V.Y) * (1 + (V.δ - V.Y) / (V.Y + extra a V.Y)) := by
    rw [mul_add,mul_one,← mul_div_assoc,← sub_lt_iff_lt_add',
      ← sub_lt_iff_lt_add',lt_div_iff₀ hs]
    linarith only [he]
  refine h0.trans_le (add_le_add le_rfl ?_)
  have hδY := V.Yγ.trans (V.γn.trans (V.ny.trans
    (V.yp.trans (V.pN.trans V.Nδ))))
  have hdn := sub_pos.mpr hδY
  exact mul_le_mul (by linarith only [V.nY,V.γn])
    (add_le_add le_rfl (div_le_div₀ hδ.le (sub_le_sub_left V.nY.le _) hf ex))
    (by positivity) (sub_nonneg.mpr (V.oneK.trans V.kn).le)


end SPR.N9.FreeRate.View
end
