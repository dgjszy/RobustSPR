import SPR.N9.SingleWindow.Burden

/-!
# Use the first contact to set the scale for the other two readings
-/
noncomputable section
namespace SPR.N9.SingleWindow
open Twelve
variable (D : Frame)

def rate (t : ℝ) :=
  (t - D.r) * (t - D.s) / (t - D.c) * ((D.i - t) / (D.i - D.τ))*
    ((D.h - t) / (D.h - D.τ)) * ((D.d - D.τ) / (D.d - t))

def seed (t : ℝ) := ((t - D.α) / t) * D.bundle t

theorem start (h : D.Live) :
    D.g * (D.d - D.τ) = D.mass * (D.i - D.τ) * (D.h - D.τ) * seed D D.τ := by
  rw [h.start_eq,D.unbundle,Frame.initial,seed]
  ac_rfl

theorem seed_pos : 0 < seed D D.τ :=
  mul_pos (div_pos (sub_pos.mpr D.ατ) (D.αp.trans D.ατ)) D.bundle_pos

private theorem exchange_aux {g m f a i h d : ℝ} (hi : 0 < i) (hh : 0 < h)
    (e : g * d = m * i * h * a) (j k l u v : ℝ) :
    m * (f * u * (j / l) * (k * v)) * a =
      g * (f * (j / i) * (k / h) * (d / l)) * (u * v) := by
  have hj := div_mul_cancel₀ j hi.ne'
  have hk := div_mul_cancel₀ k hh.ne'
  calc
    _ = m * i * h * a * (f * (j / i) * (k / h) * l⁻¹ * u * v) := by
      rw [div_eq_mul_inv j l]
      linear_combination -(m * a * f * k * l⁻¹ * u * v) * hj -
        (m * a * f * i * (j / i) * l⁻¹ * u * v) * hk
    _ = _ := by rw [← e,div_eq_mul_inv d l]; ac_rfl

theorem exchange (h : D.Live) (t : ℝ) :
    D.mass * burden D t * seed D D.τ = D.g * rate D t * seed D t :=
  exchange_aux (sub_pos.mpr D.τi) (sub_pos.mpr D.τh) (start D h)
    (D.i-t) (D.h-t) (D.d-t) ((t-D.α)/t) (D.bundle t)
    (f := (t-D.r)*(t-D.s)/(t-D.c))


theorem seed_gain {t : ℝ} (ht : D.τ < t) :
    (D.τ - D.α) / D.τ < (t - D.α) / t := by
  have hp := D.αp.trans D.ατ
  rw [div_lt_div_iff₀ hp (hp.trans ht)]
  linarith only [mul_pos D.αp (sub_pos.mpr ht)]

theorem ratio {a b t : ℝ} (ht : D.τ < t) (ha : t < a) (hb : a < b) :
    (b - D.τ) / (a - D.τ) < (b - t) / (a - t) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (ht.trans ha)) (sub_pos.mpr ha)]
  linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hb)]

end SPR.N9.SingleWindow
end
