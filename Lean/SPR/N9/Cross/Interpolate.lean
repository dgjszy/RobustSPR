import SPR.N9.Cross.Endpoints

/-!
# Secant interpolation in the distance slack
-/

namespace SPR.N9.Cross

noncomputable section

theorem f_pos {n z : ℝ} (hn : 0 < n) (hz : 1 < z) : 0 < f n z :=
  div_pos (mul_pos hn (sub_pos.mpr hz)) (add_pos hn (zero_lt_one.trans hz))

theorem f_scale {n z : ℝ} (hn : 0 < n) (hz : 0 < z) :
    (1 + z / n) * f n z = z - 1 := by
  unfold f
  field_simp

theorem lower {n r a : ℝ} (hn : 0 < n) (hr : 1 < r) (ha : r < a) :
    (1 + a / n) * (f n a - f n r) ≤ a - r := by
  have hz := zero_lt_one.trans hr
  rw [mul_sub,f_scale hn (hz.trans ha)]
  have h := mul_le_mul_of_nonneg_right
    (add_le_add_right (div_le_div_of_nonneg_right ha.le hn.le) 1) (f_pos hn hr).le
  rw [f_scale hn hz] at h
  linarith only [h]

theorem square {n z : ℝ} (hn : 0 < n) (hz : 1 < z) :
    4 * (f n z) ^ 2 ≤ n * (z - 1) := by
  have hp := zero_lt_one.trans hz
  unfold f
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hz.le) (add_nonneg (sq_nonneg (n - z))
    (show 0 ≤ 4 * n by positivity))]

namespace Domain

variable (C : Domain)

theorem interior {h : ℝ} (hh : 0 ≤ h) (hp : h ≤ C.p - C.s) :
    0 ≤ bill C.n C.s C.t C.a C.b C.B C.p C.m C.q
      ((1 + C.a / C.n) * (C.s + h)) h C.Z := by
  have hc := C.endpoint false
  have hd := C.endpoint true
  change 0 ≤ bill _ _ _ _ _ _ _ _ _ (C.a - 1) (C.p - C.s) _ at hd
  change 0 ≤ bill _ _ _ _ _ _ _ _ _ ((1 + C.a / C.n) * C.s) 0 _ at hc
  have ha : (1 + C.a / C.n) * C.p = C.a - 1 := f_scale C.np C.a₀
  rw [← ha] at hd
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (show C.s < C.p from C.cheap))
  have he := mul_nonneg hc (sub_nonneg.mpr hp)
  have hj := mul_nonneg hd hh
  unfold bill base at he hj ⊢
  linarith only [he,hj]

end Domain
end
end SPR.N9.Cross

