import SPR.N9.FreeRows.Unit

/-!
# Separate the last two contacts from the same reference line
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def mark (t : ℝ) := V.γ / (V.Y * V.Ω) * V.angle t * (V.N * (V.δ - t) / (V.N - t))
def rise (t : ℝ) := (t + V.τ) / t * (V.χ t * V.mark t - 1)

theorem γp : 0 < V.γ := V.Yp.trans V.Yγ
theorem γδ : V.γ < V.δ :=
  V.γn.trans (V.ny.trans (V.yp.trans (V.pN.trans V.Nδ)))
theorem Aγ : V.A < V.γ := V.A1.trans (V.nY.trans V.Yγ)
theorem γp' : V.γ < V.p := V.γn.trans (V.ny.trans V.yp)
theorem np' : V.n < V.p := V.ny.trans V.yp
theorem Nq : V.N < V.q := V.Nδ.trans V.δq
theorem pδ : V.p < V.δ := V.pN.trans V.Nδ

theorem mark_p : 1 < V.mark V.p := by
  have h := mul_pos V.Yp V.Ωp
  have h₁ : V.δ < V.N * (V.δ - V.p) / (V.N - V.p) := by
    rw [lt_div_iff₀ (sub_pos.mpr V.pN)]
    linarith only [mul_pos V.pp (sub_pos.mpr V.Nδ)]
  have h₂ := V.angle_large (V.Aγ.trans V.γp')
  have hg := div_pos V.γp h
  have hd := V.Np.trans V.Nδ
  have he : 1 < V.γ / (V.Y * V.Ω) * V.δ := by
    rw [div_mul_eq_mul_div,one_lt_div h]
    exact V.even_upper
  exact (he.trans (mul_lt_mul_of_pos_left h₁ hg)).trans
    (mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right hg h₂) (hd.trans h₁))

theorem mark_falls : V.mark V.q < V.mark V.p := by
  have h₁ : V.N * (V.δ - V.q) / (V.N - V.q) < V.N * (V.δ - V.p) / (V.N - V.p) := by
    rw [← neg_sub V.q V.δ,← neg_sub V.q V.N,mul_neg,neg_div_neg_eq,
      div_lt_div_iff₀ (sub_pos.mpr V.Nq) (sub_pos.mpr V.pN)]
    linarith only [mul_pos V.Np (mul_pos (sub_pos.mpr V.pq) (sub_pos.mpr V.Nδ))]
  have h₂ := V.angle_falls (V.Aγ.trans V.γp') V.pq
  have h₃ := one_pos.trans (V.angle_large (V.Aγ.trans (V.γp'.trans V.pq)))
  have hg := div_pos V.γp (mul_pos V.Yp V.Ωp)
  have hd := div_pos (mul_pos V.Np (sub_pos.mpr V.pδ)) (sub_pos.mpr V.pN)
  exact (mul_lt_mul_of_pos_left h₁ (mul_pos hg h₃)).trans
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₂ hg) hd)


end SPR.N9.FreeRate.View
end
