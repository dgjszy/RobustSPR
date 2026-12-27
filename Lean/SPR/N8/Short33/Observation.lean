import SPR.N8.Short33.Finite

/-!
# Checking the finite comparison at the original five observations
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

variable (h : R.Low) (hs : 0 < R.σ)
include h hs

theorem at_finite_p : (H.finite h hs).J R.p < R.γ - R.p := by
  rw [H.finite_eq h hs H.pq.le, H.Fend (.inl rfl)]
  convert H.last_p (H.endFactor h H.yp'.le H.pq) using 1
  unfold Frame.factor
  ring

theorem at_finite_q : R.γ - R.q < (H.finite h hs).J R.q := by
  rw [H.finite_eq h hs le_rfl, H.Fend (.inr rfl)]
  have h₁ := H.last_q
  rw [← H.qFactor h] at h₁
  convert h₁ using 1
  unfold Frame.factor
  ring

theorem at_finite_y :
    R.priceY * (R.p - R.y) ≤ (H.finite h hs).J R.y := by
  rw [H.finite_eq h hs H.yq.le, H.Fy]
  apply le_of_lt
  convert H.scaled_y (H.endFactor h le_rfl H.yq) using 1
  unfold Frame.factor
  ring

theorem at_finite_v {a : ℝ} (ha : 0 < a)
    (he : a * (R.q - R.A) / (R.q - R.i) ≤ 1 / R.f R.q) :
    a * (R.Y - R.v) ≤ (H.finite h hs).J R.v := by
  rw [H.finite_eq h hs H.vq.le, H.Fv]
  apply le_of_lt
  convert H.scaled_v ha (he.trans (H.factor_ge h le_rfl H.vq.le)) using 1
  unfold Frame.factor
  ring

theorem at_finite_x {a : ℝ} (ha : 0 < a)
    (he : a * (R.q - R.A) / (R.q - R.i) ≤ 1 / R.f R.q) :
    a * ((1 - R.A) * R.b 1 * ((R.O - 1) / R.z)) ≤ -(H.finite h hs).J 1 := by
  rw [H.finite_eq h hs H.q1.le, ← neg_div, ← neg_div, H.Fx]
  apply le_of_lt
  convert H.scaled_x ha (he.trans (H.factor_ge h H.v1.le H.q1.le)) using 1
  unfold Frame.factor
  ring

theorem finite_demand {a : ℝ} (ha : 0 < a)
    (he : a * (R.q - R.A) / (R.q - R.i) ≤ 1 / R.f R.q) (hab : 1 ≤ a + a * R.tA) :
    R.Demand a (a * R.tA) 1 :=
  ((H.finite h hs).toTest H R.γ (H.at_finite_p h hs) (H.at_finite_q h hs)).original H
    ha hab (H.at_finite_v h hs ha he) (H.at_finite_x h hs ha he) rfl (H.at_finite_y h hs)

end Valid

end
end SPR.N8.Tail33
