import SPR.N9.ThirdFloor.Intercept

/-!
# Recovering the η dependence of the second chord

The normalized low slope evaluated just below the high pole
is bounded with a strictly positive remainder.
-/

noncomputable section
namespace SPR.N9.ThirdFloor
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)
open Chord9 Secant

theorem rate_at {a b k y h : ℝ} (ha : a < k) (hb : k < b)
    (hy : 0 < y) (hk : k * y < 1) (hh : h * y < 1) :
    (h - a) * (h - b) < (h - rate y (pair a b k y)) * (h - k) := by
  have hp := sub_pos.mpr hk
  rw [rate,Secant.pair]
  have hp₁ : 0 < 1 - y * k := by rwa [mul_comm]
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) (sub_pos.mpr hh),
    mul_pos hy (mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) (sub_pos.mpr hh))]

theorem keep_eta :
    (h M - R M) * (h M - P M) < inverseMax M * h M * (h M - η M) := by
  have hz := RiseData.zp M
  have hk := div_pos (RiseData.kp M) hz
  have ht := (low M).hi
  have hr := rate_at (low M).RH (low M).HP (pp M (Descent.fifthRow M))
    (Low.prod (pp M _) (small M _).le ht) (domain M _)
  have hs : Chord9.first M < k M / z M := (first_below M).trans
    (div_lt_div_of_pos_right (((sz M).trans ((zl M).trans (lh M))).trans (before M)) hz)
  have he : (1 - inverseMax M) * (h M / z M) < second M := by
    apply lt_of_mul_lt_mul_right _ hk.le
    rw [mul_comm (second M)]
    exact (product_loss M).trans (mul_lt_mul_of_pos_right hs (right_good M).pos)
  have hv := div_lt_div_of_pos_right
    ((ηe M).trans ((RootFee.ze M).trans ((zl M).trans (lh M)))) hz
  change (h M / z M - R M / z M) * (h M / z M - P M / z M) <
    (h M / z M - second M) * (h M / z M - η M / z M) at hr
  have hf : (h M / z M - R M / z M) * (h M / z M - P M / z M) <
      inverseMax M * (h M / z M) * (h M / z M - η M / z M) := by
    linarith only [hr,mul_lt_mul_of_pos_right he (sub_pos.mpr hv)]
  field_simp at hf
  linarith only [hf]

theorem offset : z M - (h M - z M) - (z M - e M) < η M := by
  linarith only [odd_cap M,ig M,Secant.hw M]

theorem low_charge :
    (z M - R M) * (h M - P M) < inverseMax M * z M * ((z M - e M) + 2 * (h M - z M)) := by
  have hx := (zl M).trans (lh M)
  have hk := mul_pos (R_pos M) (sub_pos.mpr hx)
  have hv := mul_pos hk (sub_pos.mpr ((Pz M).trans hx))
  apply lt_of_mul_lt_mul_right _ ((RiseData.zp M).trans hx).le
  linarith only [hv,mul_lt_mul_of_pos_right (keep_eta M) (RiseData.zp M),
    mul_pos (mul_pos (mul_pos (inv_pos M) (RiseData.zp M)) ((RiseData.zp M).trans hx))
      (sub_pos.mpr (offset M))]

end SPR.N9.ThirdFloor
end
