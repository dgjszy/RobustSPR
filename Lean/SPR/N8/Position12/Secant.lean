import SPR.N8.High33.Long

/-!
# A bound on the far pole from the unscaled secant
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Test

variable {R : Frame} (T : Test R) (H : Valid R)

include H

theorem Vp : 0 < T.V := by
  have hv := H.vp'.trans H.pq
  have hl := hv.trans T.qL
  exact div_pos (mul_pos T.cp (mul_pos (sub_pos.mpr H.vd)
    (sub_pos.mpr (H.v1.trans (H.y1.trans H.yj))))) (mul_pos (sub_pos.mpr H.vh) (sub_pos.mpr hl))

omit H in
theorem remove {t : ℝ} (hl : t < T.L) :
    (T.L - t) * T.J t = T.c * ((R.d - t) * (R.j - t)) / (R.h - t) := by
  rw [J, div_mul_eq_div_div, mul_div_cancel₀ _ (sub_pos.mpr hl).ne']

/-- Cancelling the far pole makes the slope comparison across h linear. -/
theorem far_chord :
    (R.q - R.p) * ((T.L - R.v) * T.J R.v) + (R.p - R.v) * ((T.L - R.q) * T.J R.q) <
      (R.q - R.v) * ((T.L - R.p) * T.J R.p) := by
  rw [T.remove (H.vq.trans T.qL), T.remove T.qL,
    T.remove (H.pq.trans T.qL)]
  have hv := sub_pos.mpr H.vh
  rw [← neg_sub R.p R.h, ← neg_sub R.q R.h]
  have hp := sub_pos.mpr H.hpt
  have hq := sub_pos.mpr H.hq
  have hc := T.cp
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr (H.d1.trans H.h1))
    (sub_pos.mpr (H.hy.trans H.yj))) (mul_pos (mul_pos (sub_pos.mpr H.vp')
      (sub_pos.mpr H.vq)) (sub_pos.mpr H.pq))]

theorem pole_distance (hp : T.J R.p < T.e - R.p)
    (hq : T.e - R.q < T.J R.q) (he : T.e ≤ R.n) :
    (R.p - R.v) * (R.q - R.v) < (R.n - R.v) * (T.L - R.v) := by
  have hp' := mul_lt_mul_of_pos_left hp (mul_pos (sub_pos.mpr H.vq)
    (sub_pos.mpr (H.pq.trans T.qL)))
  have hq' := mul_lt_mul_of_pos_left hq (mul_pos (sub_pos.mpr H.vp') (sub_pos.mpr T.qL))
  have hh : 0 < (R.q - R.p) * (T.L - R.v) * T.J R.v :=
    mul_pos (mul_pos (sub_pos.mpr H.pq) (sub_pos.mpr (H.vq.trans T.qL))) (T.Vp H)
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr H.pq).le
  linarith only [T.far_chord H, hp', hq', hh, mul_le_mul_of_nonneg_left he
    (mul_pos (sub_pos.mpr H.pq) (sub_pos.mpr (H.vq.trans T.qL))).le]

end Test

end
end SPR.N8.Tail33
