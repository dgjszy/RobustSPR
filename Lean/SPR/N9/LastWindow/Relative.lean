import SPR.N9.LastWindow.Curvature
import SPR.N9.LateMirror.Slope

/-!
# Bounds for the logarithmic derivatives in physical units

Every charge appearing after subtraction is dominated by that
at the last cubic root. The second slope bound keeps the ordering m > d.
-/
namespace SPR.N9.TerminalGap.Roots
noncomputable section
open LastWindow
variable (R : Roots) {p q P Q A B U V k : ℝ}

theorem lower_scale (h : R.j < p) (hu : 0 ≤ U) (e : R.Station p A U) :
    -3 < (p - R.j) * A := by
  have f := R.floor h hu e
  have hm := left R.mj h
  have hs := left (R.sm.trans R.mj) h
  unfold invAt at hm hs
  rw [mul_comm, ← div_lt_iff₀ (sub_pos.mpr h)]
  simp only [div_eq_mul_inv] at f hm hs ⊢
  linarith only [f, hm, hs]

theorem upper_scale (h : R.j < q) (hv : V ≤ 4 / q) (e : R.Station q B V) :
    (q - R.j) * B < 1 := by
  have f := R.two_fees h e hv
  have hd := left R.dm (R.mj.trans h)
  unfold invAt at hd
  rw [mul_comm, ← lt_div_iff₀ (sub_pos.mpr h)]
  simp only [div_eq_mul_inv] at f hd ⊢
  linarith only [f, hd]

theorem uniform (hp : R.j < p) (hq : p < q) (h : R.Station p A U) (g : R.Station q B V)
    (hw : V - U ≤ 3 * (q - p) / (p * q)) :
    B - A < 6 * (q - p) / ((p - R.j) * (q - R.j)) := by
  have hd := sub_pos.mpr hq
  have hm := mul_lt_mul_of_pos_left (cost_lt R.mj hp hq) hd
  have hs := mul_lt_mul_of_pos_left (cost_lt (R.sm.trans R.mj) hp hq) hd
  have f := R.difference hp hq h g hw
  rw [div_eq_mul_one_div]
  change B - A < 6 * (q - p) * charge p q R.j
  linarith only [hm, hs, f]

theorem bend (hp : R.j < p) (hq : p < q) (h : R.Station p A U) (g : R.Station q B V)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hb : V ≤ 4 / q)
    (hw : V - U ≤ 3 * (q - p) / (p * q))
    (hP : 0 < P) (hk : 0 < k) (hc : Q * (p - R.s) < P * (q - R.s))
    (he : Q = P + (q - p) * (P * A + (q - p) * k))
    (hf : P = Q - (q - p) * (Q * B - (q - p) * k)) :
    2 * k * (p - R.j) * (q - R.j) < 15 * P := by
  have hm : (p - R.j) * Q < (q - R.j) * P := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ((R.sm.trans R.mj).trans hp).le)
    linear_combination mul_lt_mul_of_pos_left hc (sub_pos.mpr hp) +
      mul_pos (mul_pos (sub_pos.mpr (R.sm.trans R.mj)) (sub_pos.mpr hq)) hP
  refine curvature (sub_pos.mpr hp) (sub_lt_sub_right hq R.j) hP hk (R.lower_scale hp hu h)
    (R.lower_scale (hp.trans hq) hv g) (R.upper_scale (hp.trans hq) hb g) ?_ ?_ hm ?_
  · rw [sub_sub_sub_cancel_right, he]
  · rw [sub_sub_sub_cancel_right]
    exact hf
  · rw [sub_sub_sub_cancel_right]
    exact R.uniform hp hq h g hw

end
end SPR.N9.TerminalGap.Roots
