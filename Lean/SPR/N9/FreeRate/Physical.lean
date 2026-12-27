import SPR.N9.FreeRate.Transfer

/-!
# Charging the unmodified quartic width at a chosen pivot
-/

noncomputable section
namespace SPR.N9.FreeRate

open Width115
variable (D : Axis) {u : ℝ}

theorem axis_cost :
    (D.γ - D.k) * (D.γ - D.i) ≤ (D.δ - D.i + (D.γ - D.k)) * D.opening + D.prod := by
  have h := D.price_nonneg
  rw [D.price_eq] at h
  replace h := nonneg_of_mul_nonneg_right h D.gp
  unfold Axis.rest Axis.opening at *
  linarith only [h]

theorem axis_den (u : ℝ) :
    den (D.γ - u + (u - D.i)) (D.δ - u + (u - D.i)) (D.γ - D.k) (u - D.α - (u - D.i)) =
      D.divisor := by
  unfold den Axis.divisor Axis.before Axis.sumGap
  ring

/-- Change the origin without changing the leading coefficient or the width. -/
def ofAxis (hi : D.i ≤ u) (hk : u < D.k) : Pair where
  k := D.γ - u
  n := D.δ - u
  K := D.γ - D.k
  s := u - D.i
  τ := u - D.α
  r := D.opening
  q := D.prod
  θ := D.p / D.g
  N := D.n - u
  kp := sub_pos.mpr (hk.trans D.kg)
  kn := by linarith only [D.gd]
  Kp := sub_pos.mpr D.kg
  Kk := by linarith only [hk]
  sp := sub_nonneg.mpr hi
  st := by linarith only [D.ai]
  rp := (div_pos (mul_pos (sub_pos.mpr D.kg) D.before_pos) D.divisor_pos).trans_le D.space
  rK := sub_lt_self _ D.gap_pos
  qp := D.prod_pos
  top := (div_le_one D.gp).mpr (sub_nonneg.mp (D.top_eq.symm ▸ D.width.coeff 4))
  bottom := by
    rw [div_mul_eq_mul_div,le_div_iff₀ D.gp,mul_comm _ D.g]
    exact D.late ((D.ap.trans D.ai).le.trans hi)
  space_pay := by
    rw [space,axis_den]
    convert D.space using 2
    unfold Axis.before
    ring
  product_pay := by
    rw [axis_den]
    convert D.product using 2
    ring
  second := by linarith only [axis_cost D]
  early := by
    unfold Axis.opening Axis.gap
    linarith only [D.ar,D.rp]
  sum := by
    unfold Axis.opening Axis.gap Axis.prod
    linarith only [sq_nonneg (D.π - D.ρ)]



theorem rate_eq (hi : D.i ≤ u) (hk : u < D.k) {t : ℝ} (ht : 0 < t) :
    (ofAxis D hi hk).rate t =
      (D.p / D.g) * (D.n - u) * ((u + t - D.α) * (u + t - D.i)) / ((u + t - D.ρ) * (u + t - D.π)) := by
  have ha : 0 < t + (u - D.α) := by linarith only [ht,hi,D.ai]
  have hi' : 0 < t + (u - D.i) := by linarith only [ht,hi]
  have he : 1 + (D.γ - D.k - D.opening + D.prod / (t + (u - D.α))) / (t + (u - D.i)) =
      (u + t - D.ρ) * (u + t - D.π) / ((u + t - D.α) * (u + t - D.i)) := by
    rw [show u + t - D.α = t + (u - D.α) by ring,show u + t - D.i = t + (u - D.i) by ring]
    field_simp
    unfold Axis.opening Axis.gap Axis.prod
    ring
  dsimp only [Pair.rate,Pair.charge,ofAxis]
  rw [he,div_div_eq_mul_div]

theorem axis_room (hi : D.i ≤ u) (hk : u < D.k) :
    (ofAxis D hi hk).n + D.opening ≤ (ofAxis D hi hk).N := by
  have hN : 0 < (ofAxis D hi hk).N :=
    sub_pos.mpr (hk.trans (D.kg.trans (D.gd.trans D.dn)))
  exact (ofAxis D hi hk).bottom.trans (mul_le_of_le_one_left hN.le (ofAxis D hi hk).top)

end SPR.N9.FreeRate
end
