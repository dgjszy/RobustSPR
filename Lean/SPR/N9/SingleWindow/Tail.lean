import SPR.N9.SingleWindow.Rate

/-!
# Lower bound by three increasing homographic ratios
-/
noncomputable section
namespace SPR.N9.SingleWindow
open Twelve
variable (D : Frame)

theorem seed_bound {t z : ℝ} (ht : D.τ < t) (hx : t ≤ D.x)
    (hz : z * D.back D.τ ≤ D.back t) (hp : 0 < z) :
    z * seed D D.τ < seed D t := by
  have hj := hx.trans_lt D.xj'
  have hb := hx.trans_lt D.xβ
  have hf : 0 < D.premium D.τ := div_pos (sub_pos.mpr D.τl) (sub_pos.mpr D.τj)
  have hg : 0 < D.back D.τ := div_pos (sub_pos.mpr D.τn) (sub_pos.mpr D.τν)
  have he : 0 < D.risk D.τ := div_pos (sub_pos.mpr D.τk) (sub_pos.mpr D.τβ)
  have hs := div_pos (sub_pos.mpr D.ατ) (D.αp.trans D.ατ)
  have ha : D.premium D.τ < D.premium t := ratio D ht hj (D.jδ.trans D.δl)
  have hr : D.risk D.τ < D.risk t := ratio D ht hb D.βk
  have hc := mul_lt_mul ha hz (mul_pos hp hg) (hf.trans ha).le
  have hv := mul_lt_mul_of_pos_right hc he
  have hm := mul_lt_mul_of_pos_left hr (mul_pos (hf.trans ha) ((mul_pos hp hg).trans_le hz))
  have hk := mul_lt_mul (seed_gain D ht) (hv.trans hm).le
    (mul_pos (mul_pos hf (mul_pos hp hg)) he) (hs.trans (seed_gain D ht)).le
  refine lt_of_eq_of_lt ?_ hk
  rw [seed,Frame.bundle]
  ac_rfl

theorem charge_rate (h : D.Live) {t z : ℝ} (ht : D.τ < t) (hx : t ≤ D.x)
    (hz : z * D.back D.τ ≤ D.back t) (hp : 0 < z) (hr : 0 < rate D t) :
    D.g * rate D t * z < D.mass * burden D t := by
  apply (mul_lt_mul_iff_left₀ (seed_pos D)).mp
  rw [exchange D h,mul_assoc _ z]
  exact mul_lt_mul_of_pos_left (seed_bound D ht hx hz hp) (mul_pos D.gp hr)

theorem inner (h : D.Live) {t : ℝ} (hs : D.s < t) (hi : t < D.i) :
    D.g * rate D t < D.mass * burden D t := by
  have hx := (hi.trans D.id').trans D.dx
  have ht := D.τs.trans hs
  have ha : D.back D.τ < D.back t := ratio D ht (hx.trans D.xν') (D.νδ.trans D.δn)
  have hr : 0 < rate D t :=
    mul_pos (mul_pos (mul_pos (div_pos (mul_pos (sub_pos.mpr (D.rs'.trans hs))
      (sub_pos.mpr hs)) (sub_pos.mpr (D.cs.trans hs)))
      (div_pos (sub_pos.mpr hi) (sub_pos.mpr D.τi)))
      (div_pos (sub_pos.mpr (hx.trans (D.xβ.trans D.βh))) (sub_pos.mpr D.τh)))
      (div_pos (sub_pos.mpr D.τd) (sub_pos.mpr (hi.trans D.id')))
  simpa only [mul_one] using charge_rate D h ht hx.le
    (show 1 * D.back D.τ ≤ D.back t by rw [one_mul]; exact ha.le) one_pos hr

end SPR.N9.SingleWindow
end
