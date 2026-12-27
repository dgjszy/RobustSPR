import SPR.N9.FreeRows.Limit

/-!
# Strict decline of the angular factor on the tail
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem α0 : V.α < 0 :=
  (V.αr.trans (V.rρ.trans (V.ρη.trans V.ηξ))).trans_le V.ξ0

theorem angle_eq {t : ℝ} (ht : V.A < t) :
    V.angle t = 1 + (V.A - V.i + V.β + V.T₀/(t - V.α)) / (t - V.A) := by
  have ha := sub_pos.mpr ((V.α0.trans V.Ap).trans ht)
  have hb := sub_pos.mpr ht
  unfold angle
  field_simp
  ring

theorem angle_large {t : ℝ} (ht : V.A < t) : 1 < V.angle t := by
  rw [V.angle_eq ht]
  have ha := sub_pos.mpr ((V.α0.trans V.Ap).trans ht)
  exact lt_add_of_pos_right _ (div_pos (add_pos (add_pos (sub_pos.mpr V.iA)
    V.beta_pos) (div_pos V.T_pos ha)) (sub_pos.mpr ht))

theorem angle_falls {t u : ℝ} (ht : V.A < t) (hu : t < u) :
    V.angle u < V.angle t := by
  rw [V.angle_eq ht,V.angle_eq (ht.trans hu)]
  have ha := sub_pos.mpr ((V.α0.trans V.Ap).trans ht)
  have h := sub_pos.mpr ht
  have hi := sub_pos.mpr V.iA
  have hb := V.beta_pos
  have hq := V.T_pos
  have h₀ := sub_pos.mpr ((V.α0.trans V.Ap).trans (ht.trans hu))
  apply add_lt_add_right
  refine lt_of_lt_of_le (div_lt_div_of_pos_left (by positivity) h
    (sub_lt_sub_right hu V.A)) ?_
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (div_le_div_of_nonneg_left hq.le ha (sub_le_sub_right hu.le _))) h.le

/-- The extra hypothesis to be contradicted. Only the four earlier rows need
comparison with q. The bound is closed at equality. -/
structure Low : Prop where
  last : 1 ≤ V.χ V.q
  drop : ∀ t ∈ [V.v,1,V.y,V.p],
    (V.q + V.τ) * (V.χ V.q - 1) * t ≤ (t + V.τ) * (V.χ t - 1) * V.q

theorem qp : 0 < V.q := V.pp.trans V.pq

theorem Low.bound {V : View} (H : V.Low) {t : ℝ}
    (h : t ∈ [V.v,1,V.y,V.p]) (ht : 0 < t) : 1 ≤ V.χ t := by
  have hq := V.qp
  have hτ := V.τp
  have hl := sub_nonneg.mpr H.last
  have he := (show 0 ≤ (V.q + V.τ) * (V.χ V.q - 1) * t by positivity).trans (H.drop t h)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left he hq)
    (by positivity))


end SPR.N9.FreeRate.View
end
