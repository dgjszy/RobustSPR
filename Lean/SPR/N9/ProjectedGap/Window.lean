import SPR.N9.Ratio115.Head

/-!
# Transporting the cost of the first four pairs to the observed sixth pin

The pole d remains in the reading. The final comparison removes the two
roots straddling the sixth pin without using the minimum over that pin.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

def earlyWeight (D : Frame) := D.window * D.latePenalty

theorem earlyWeight_gt (D : Frame) : 1 < D.earlyWeight := by
  have step {a b : ℝ} (ha : D.τ < a) (hb : a < b) :
      1 < (b - D.τ) / (a - D.τ) :=
    (one_lt_div (sub_pos.mpr ha)).mpr (sub_lt_sub_right hb _)
  exact one_lt_mul_of_lt_of_le
    (one_lt_mul_of_lt_of_le (step D.τa (D.aρ.trans D.ρη)) (step D.τb (D.bc.trans D.cπ)).le)
    (one_lt_mul_of_lt_of_le (step D.τa D.aρ) (step D.τb D.bc).le).le

namespace Fifth
variable {D : Frame} (F : D.Fifth)

include F in
theorem fixed_window {p q : ℝ} (h : D.Live) (hn : D.ν < D.m)
    (hj : D.j < p) (hq : p < q)
    (hs : D.L.val D.τ / (p - D.τ) / (q - D.τ) < D.L.val D.x / (p - D.x) / (q - D.x)) :
    D.earlyWeight * (q - D.x) * (D.d - D.τ) * (D.x - D.i) <
      (q - D.τ) * (D.i - D.τ) * (D.x - D.d) := by
  have hx := sub_pos.mpr (D.xj'.trans (hj.trans hq))
  have ht := sub_pos.mpr (D.τj.trans (hj.trans hq))
  have hb := div_pos (sub_pos.mpr D.τd) (sub_pos.mpr D.τi)
  have he : (D.β - D.x) / (D.k - D.x) < (D.β - D.τ) / (D.k - D.τ) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (D.xβ.trans D.βk)) (sub_pos.mpr D.τk)]
    linarith only [mul_pos (sub_pos.mpr D.τx) (sub_pos.mpr D.βk)]
  have hp := F.upper_pos hn hj
  have hc := (lt_div_iff₀ hp).mp (F.floor_fee hn hj)
  have hm := (h.gate hj hq hs).trans
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (F.major hn hj) D.kernel_pos) ht)
  rw [D.kernel_start, D.kernel_end] at hm
  have h₀ := div_pos (sub_pos.mpr D.xβ) (sub_pos.mpr (D.xβ.trans D.βk))
  have hw := (mul_lt_mul_of_pos_right (mul_lt_mul hc (mul_lt_mul_of_pos_left he hb).le
    (mul_pos hb h₀) (cost_pos hn hj).le) hx).trans hm
  apply lt_of_mul_lt_mul_left _ (mul_pos hp h₀).le
  have hi := sub_pos.mpr D.τi
  have hid := sub_pos.mpr (D.id'.trans D.dx)
  have hk := sub_pos.mpr (D.xβ.trans D.βk)
  unfold earlyWeight
  field_simp at hw ⊢
  linarith only [hw]

end Fifth
end
end SPR.N9.Twelve.Frame
