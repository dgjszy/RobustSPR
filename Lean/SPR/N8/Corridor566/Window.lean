import SPR.N8.Corridor566.Odd
import SPR.N8.Corridor566.Middle

/-!
# An upper bound for the second lower even root at every test point
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

variable {w : ℝ} (hw : 0 < w)
  (hw' : 1 - w ≤ 2 * ((1 - D.η) / (D.n - 1)))

include V hw'

private theorem odd_window {t : ℝ} (hs : D.s < t) (hi : t < D.i) :
    D.g * (w * ((1 - t) * (D.k - t) * (D.n - t))) < D.H t := by
  have ht := D.ws.trans hs
  have hk := hi.trans (D.ix.trans D.xk)
  have hn := hi.trans (D.ix.trans D.xn)
  have hp := sub_pos.mpr ht
  have hv := sub_pos.mpr hk
  have hu := sub_pos.mpr hn
  have ha := sub_pos.mpr D.ηw
  have hnp := sub_pos.mpr D.wn
  rw [← mul_div_assoc, le_div_iff₀ hnp] at hw'
  have h₂ : (D.k - t) * (D.n - t) + 2 * (t - 1) * (D.k - t) * (D.n - t) / (D.n - 1)
      ≤ (D.k - 1) * (D.n - 1) := by
    have he := mul_le_mul_of_nonneg_left (sub_le_sub_left ht.le D.n)
      (by positivity : 0 ≤ 2 * (t - 1) * (D.k - t))
    have hi' := (div_le_iff₀ hnp).mpr he
    linarith only [hi', mul_nonneg hp.le (sub_nonneg.mpr D.kn.le), sq_nonneg (t - 1)]
  have h₃ := mul_le_mul_of_nonneg_right hw'
    (by positivity : 0 ≤ (t - 1) * (D.k - t) * (D.n - t))
  have h₄ : (t - 1) * (1 - w) * (D.k - t) * (D.n - t) ≤
      (1 - D.η) * ((D.k - 1) * (D.n - 1) - (D.k - t) * (D.n - t)) := by
    apply le_of_mul_le_mul_right _ hnp
    have ht' := (div_le_iff₀ hnp).mp (le_sub_iff_add_le'.mpr h₂)
    linarith only [h₃, mul_le_mul_of_nonneg_left ht' ha.le]
  have h := V.odd.mono zero_le_one ht.le
  unfold gap h₀ at h
  linarith only [h, mul_le_mul_of_nonneg_left h₄ D.gp.le, at_one D]

private theorem lower_window {t : ℝ} (hs : D.s < t) (hi : t < D.i) :
    D.before t * z t D.i <
      D.μ * (w * ((t - D.c) * (t - 1) * z t D.d * z t D.j * z t D.k * z t D.n)) := by
  have ht := D.sp.trans hs
  have hd := hi.trans (D.iv.trans D.vd)
  have hj := hi.trans (D.ix.trans D.xj)
  have hn : D.T t < 0 := mul_neg_of_pos_of_neg (add_pos D.τp ht)
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr (D.cw.trans (D.ws.trans hs))) (sub_pos.mpr hd)) (sub_pos.mpr hj))
  have he := V.left t ht.le
  rw [Q, V.left_eq ht.le, show (t - D.i) / D.i = -z t D.i by unfold z; ring, mul_neg,
    mul_neg, neg_add_eq_sub, sub_nonneg] at he
  have hu := he.trans_lt (mul_lt_mul_of_neg_left (V.odd_window hw' hs hi) hn)
  apply lt_of_mul_lt_mul_left _ (div_pos (D.norm_pos ht.le) D.μp).le
  rw [← mul_assoc _ D.μ, div_mul_cancel₀ _ D.μp.ne']
  apply hu.trans_eq
  have hd' := D.dp
  have hj' := D.jp'
  have hk' := D.kp
  have hn' := D.np
  unfold T norm z
  rw [show D.c - t = -(t - D.c) by ring, show 1 - t = -(t - 1) by ring]
  field_simp

include hw

theorem weighted_window {t : ℝ} (hs : D.s < t) :
    (t - D.r) * (t - D.s) * z t D.i < D.μ * w * ((t - D.c) * (t - 1)) := by
  have ht := D.sp.trans hs
  have hw₁ := D.ws.trans hs
  have hr := D.rw.trans hw₁
  have hc := D.cw.trans hw₁
  rcases lt_or_ge t D.i with hi | hi
  · have hx := hi.trans D.ix
    have hh := (mul_lt_mul_of_pos_right (cost D hs hx.le)
      (z_pos ht.le hi)).trans (V.lower_window hw' hs hi)
    have hd := z_pos ht.le (hx.trans D.xh)
    have hj := z_pos ht.le (hx.trans D.xj)
    have hk := z_pos ht.le (hx.trans D.xk)
    have hn := z_pos ht.le (hx.trans D.xδ)
    apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos (mul_pos hd hj) hk) hn).le
    apply lt_trans (lt_of_eq_of_lt _ hh)
    · have hu := D.μp
      have hm := z_lt ht D.dp (D.dx.trans D.xh)
      have hc' := z_lt ht D.np D.nδ
      have hd' := z_pos ht.le (hi.trans (D.iv.trans D.vd))
      have hn' := z_pos ht.le (hx.trans D.xn)
      simp only [← mul_assoc]
      gcongr
    · simp only [mul_assoc, mul_left_comm, mul_comm]
  · have he : z t D.i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) D.ip.le
    exact (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs)).le he).trans_lt
      (mul_pos (mul_pos D.μp hw) (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hw₁)))

omit hw hw' in
theorem window {t : ℝ} (hs : D.s < t) :
    (t - D.r) * (t - D.s) * z t D.i < D.μ * ((t - D.c) * (t - 1)) := by
  have he := div_pos (sub_pos.mpr D.ηw) (sub_pos.mpr D.wn)
  simpa using V.weighted_window zero_lt_one (by linarith) hs

end Scene.Valid

end
end SPR.N8.Corridor566
