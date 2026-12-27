import SPR.N9.FreeRows.Final

/-!
# The weighted difference at p is strict even when the q gain equals one
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem rise_pos (H : V.Low) : 0 < V.rise V.p := by
  have h := H.bound (by simp : V.p ∈ [V.v,1,V.y,V.p]) V.pp
  exact mul_pos (div_pos (add_pos V.pp V.τp) V.pp)
    (sub_pos.mpr (one_lt_mul_of_le_of_lt h V.mark_p))

theorem rise_falls (H : V.Low) : V.rise V.q < V.rise V.p := by
  have h₁ := H.drop V.p (by simp)
  have h₂ : (V.q + V.τ) / V.q * (V.χ V.q - 1) ≤ (V.p + V.τ) / V.p * (V.χ V.p - 1) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ V.qp V.pp]
    exact h₁
  have h₃ : (V.q + V.τ) / V.q < (V.p + V.τ) / V.p := by
    rw [div_lt_div_iff₀ V.qp V.pp]
    linarith only [mul_pos V.τp (sub_pos.mpr V.pq)]
  have h₄ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left V.mark_falls
    (one_pos.trans_le H.last)) (div_pos (add_pos V.qp V.τp) V.qp)
  unfold rise
  have ha := mul_le_mul_of_nonneg_right h₂ (one_pos.trans V.mark_p).le
  have hb := mul_lt_mul_of_pos_right h₃ (sub_pos.mpr V.mark_p)
  linear_combination h₄ + ha + hb

def center := V.M V.p - (V.p - V.n) * (V.q + V.τ) / (V.n + V.τ)*
  ((V.M V.q - V.M V.p) / (V.q - V.p))

private theorem mark_eq {t : ℝ} (ht : 0 < t) (hn : t ≠ V.N)
    (he : V.J t * (V.N - t) = V.χ t * V.angle t * (V.γ - t) * (V.δ - t)) :
    (t + V.τ) * (V.M t - V.Y / V.γ) = V.Y / V.γ * (t - V.γ) * V.rise t := by
  have hp := V.γp
  have hy := V.Yp
  have h₀ := V.ep
  have ho := V.Op
  have hz := sub_ne_zero.mpr hn.symm
  unfold M rise mark
  field_simp
  linear_combination -(t + V.τ) * V.γ * V.N * he



/-- The intercept is above the reference Y / γ for a common quartic axis. -/
theorem center_lower (H : V.Low) : V.Y / V.γ < V.center := by
  have hn := add_pos V.n_pos V.τp
  have hqp := sub_pos.mpr V.pq
  have hp := V.mark_eq V.pp V.pN.ne V.row_p
  have hq := V.mark_eq V.qp V.Nq.ne' V.row_q
  have he : (V.n + V.τ) * (V.q - V.p) * (V.center - V.Y / V.γ) =
      (V.q - V.n) * ((V.p + V.τ) * (V.M V.p - V.Y / V.γ))-
      (V.p - V.n) * ((V.q + V.τ) * (V.M V.q - V.Y / V.γ)) := by
    unfold center
    have hg := V.γp
    field_simp
    ring
  rw [hp,hq] at he
  have ht : 0 < (V.q - V.p) * (V.n - V.γ) * V.rise V.p+
      (V.p - V.n) * (V.q - V.γ) * (V.rise V.p - V.rise V.q) :=
    add_pos (mul_pos (mul_pos hqp (sub_pos.mpr V.γn)) (V.rise_pos H))
      (mul_pos (mul_pos (sub_pos.mpr V.np') (sub_pos.mpr (V.γp'.trans V.pq)))
        (sub_pos.mpr (V.rise_falls H)))
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (mul_pos hn hqp).le
  rw [he]
  convert mul_pos (div_pos V.Yp V.γp) ht using 1
  ring

end SPR.N9.FreeRate.View
end
