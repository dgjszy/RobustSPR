import SPR.N5.Proper.LastChange
import SPR.N5.Proper.Weights

/-!
# Last corner of the quintic outer rectangle

The contact at z is double. Its remaining quadratic is controlled without
extracting square roots, by splitting at t = p.
-/

namespace SPR.N5.Proper.Frame

noncomputable section

private theorem quad {T Z H a p t : ℝ} (ht : 0 ≤ t) (hp : 0 < p)
    (hT : 0 < T) (hZ : 0 < Z) (hH : 0 < H) (ha : 0 ≤ a)
    (rel : (1 - a) * T ≤ Z) (lo : 0 ≤ H + (T - Z)) (hi : a * (T - Z) ≤ H) :
    0 ≤ T * t * (t - p) + p * H * t + p * Z * (p - t) := by
  rcases le_total p t with h | h
  · linarith only [mul_nonneg (mul_nonneg hp.le hH.le) hp.le,
      mul_nonneg hT.le (sq_nonneg (t - p)), mul_nonneg (mul_nonneg hp.le lo) (sub_nonneg.mpr h)]
  have h₁ := sub_nonneg.mpr h
  by_cases h₂ : t * T ≤ p * Z
  · linarith only [mul_le_mul_of_nonneg_right h₂ h₁, mul_nonneg (mul_pos hp hH).le ht]
  have h₃ : p - t ≤ a * p := by
    apply le_of_mul_le_mul_right _ hT
    linarith only [mul_le_mul_of_nonneg_left rel hp.le, h₂]
  have h₄ : t * T - p * Z ≤ t * (T - Z) := by
    linarith only [mul_le_mul_of_nonneg_right h hZ.le]
  linarith only [mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr (le_of_not_ge h₂)),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg ha hp.le),
    mul_le_mul_of_nonneg_right hi (mul_nonneg hp.le ht)]

variable (K : Frame)

theorem distance : 0 < K.x - K.p * K.d := by
  rw [← K.dist]
  exact mul_pos K.dpos (sub_pos.mpr K.zp)

private theorem estimate {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.T * t * (t - K.p) + K.p * ((K.c - K.p) * (K.h - K.p)) * t + K.p * K.Z * (K.p - t) := by
  have hm : 2 ≤ 1 / K.θ := (le_div_iff₀ K.weight).mpr K.half
  have hg : K.θ * ((K.c - K.p) * ((1 - K.p) * (1 / K.θ) + K.x - 1)) =
      (K.c - K.p) * (K.h - K.p) := by
    have hθ := K.weight
    unfold h
    field_simp
    ring
  have he : 1 - (K.p - K.d) / K.p = 1 / K.A := by
    have hp := K.hp
    have ha := K.aa
    field_simp
    linarith only [K.coef]
  refine quad (a := (K.p - K.d) / K.p) ht K.hp
    (mul_pos K.distance (by linarith only [K.excess]))
    (div_pos (mul_pos K.distance K.rpos) K.aa)
    (mul_pos (sub_pos.mpr (K.pl.trans K.hc)) (sub_pos.mpr (K.pl.trans K.high)))
    (div_nonneg (sub_nonneg.mpr K.dp) K.hp.le) ?_ ?_ ?_
  · rw [he, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [K.ha]) K.distance.le) K.aa.le
  · have h₀ := Last.lower K.hp K.pl K.dpos K.dp K.hc K.cx K.order hm
    simpa only [mul_add K.θ (_ * _) (Last.diff ..), hg, K.difference] using
      mul_nonneg K.weight.le h₀
  · have h₀ := Last.upper K.hp K.pl K.dpos K.dp K.hc K.cx K.order K.upper hm
    rw [← K.difference, ← hg, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₀ K.weight.le

set_option maxHeartbeats 850000 in
-- Clearing the two scaling identities below expands the full quartic.
private theorem contact (t : ℝ) :
    (K.x - K.p * K.d) * (K.P t * (t - K.p) + K.A * t * (K.h - t) * (t - K.c)) =
      (t - K.z) * (K.T * t * (t - K.p) + K.p * ((K.c - K.p) * (K.h - K.p)) * t +
        K.p * K.Z * (K.p - t)) := by
  have hz : K.p * K.Z = (K.x - K.p * K.d) * K.d * K.R := by
    have ha := K.aa
    unfold Z
    field_simp
    linear_combination -(K.x - K.p * K.d) * K.R * K.coef
  have hd : K.d * K.z = K.x := div_mul_cancel₀ _ K.zz.ne'
  rw [hz]
  unfold T P D
  rw [← K.dist]
  apply mul_left_cancel₀ K.zz.ne'
  linear_combination K.d * t * (t - K.p) * K.r_eq +
    K.R * K.d * (K.z - K.p) * (K.p - t) * (K.z - t) * hd +
    K.z * (t - K.z) * (K.c - K.p) * (K.h - K.p) * t * K.coef

/-- Pairing of the lower even and upper odd edges. -/
theorem lastCorner {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.P t * ((t - K.p) * (t - K.z)) + K.A * t * (K.h - t) * ((t - K.c) * (t - K.z)) := by
  apply nonneg_of_mul_nonneg_right _ K.distance
  rw [show _ + _ = (K.P t * (t - K.p) + K.A * t * (K.h - t) * (t - K.c)) * (t - K.z) by ring,
    ← mul_assoc, K.contact]
  linarith only [mul_nonneg (sq_nonneg (t - K.z)) (K.estimate ht)]

end
end SPR.N5.Proper.Frame
