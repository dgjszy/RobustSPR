import SPR.N9.NearAngle.Last
import SPR.N9.NearLine.Payments

/-!
# Read the angle estimate at v and 1 before pairing the two charges
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def target (s t : ℝ) := V.reduced s t / V.angle V.q

theorem earlier_angle {t : ℝ} (ha : V.A < t) (ht : t < V.q) :
    V.shareA * (t - V.A) * V.angle V.q < t - V.i := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr V.Aq).le
  linarith only [mul_le_mul_of_nonneg_right V.angle_pay (sub_nonneg.mpr ha.le),
    mul_pos (sub_pos.mpr ht) (sub_pos.mpr V.iA)]

namespace Secant
variable {V : View} {s : ℝ} (H : V.Secant s)
include H

theorem early_read : V.shareA * (V.Y - V.v) < V.target s V.v := by
  have hv := V.earlier_angle V.Av (V.v1.trans V.q1)
  have ha := sub_pos.mpr V.Av
  have hy := sub_pos.mpr (V.v1.trans V.nY)
  have hi := sub_pos.mpr (V.iA.trans V.Av)
  have hw : V.shareA * V.angle V.q < (V.v - V.i) / (V.v - V.A) := by
    rw [lt_div_iff₀ ha,mul_right_comm]
    exact hv
  rw [target,lt_div_iff₀ V.aq_pos,mul_right_comm]
  apply lt_of_mul_lt_mul_left _ V.Np.le
  refine lt_trans ?_ H.first
  rw [mul_comm V.N]
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hw hy) V.Np).trans
    (mul_lt_mul_of_pos_left (V.Nδ.trans V.δΩ) (mul_pos (div_pos hi ha) hy))

theorem unit_profit :
    V.shareA * (1 - V.A) * (V.N * V.odd 1) * V.width <
      (-V.target s 1) * V.δ * V.z := by
  have hw := V.earlier_angle V.A1 V.q1
  have hd := one_pos.trans V.δ1
  have hs := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hw V.pay_one)
    V.width_pos
  have hi := mul_pos (sub_pos.mpr V.i_lt_one) V.pay_one
  have ht := hs.trans ((mul_lt_mul_of_pos_left (sub_lt_sub_right V.δΩ 1) hi).trans_le H.unit)
  have hp : 0 < -V.reduced s 1 := by
    have he := (mul_pos hi (sub_pos.mpr V.Ω1)).trans_le H.unit
    exact pos_of_mul_pos_right (pos_of_mul_pos_left he V.z_pos.le) V.Np.le
  rw [target,← neg_div,div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ V.aq_pos]
  linarith only [ht,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right V.Nδ hp) V.z_pos]

theorem pair_price : V.shareB * V.m < V.shareA * (V.k - 1) + (-V.target s 1) := by
  have h := mul_lt_mul_of_pos_left (V.rates V.mp.le (le_max_right _ _)).2.1
    (mul_pos V.shareA_pos V.width_pos)
  change V.shareA * V.width * (V.m * V.f V.m) <
    V.shareA * V.width * (V.z * (V.k - 1) + (1 - V.A) * (V.N * V.odd 1)) at h
  have he : V.shareA * V.width * (V.m * V.f V.m) = V.shareB * V.m * (V.z * V.δ) := by
    rw [V.bz]
    linear_combination V.width * V.m * V.shareB_eq
  apply lt_of_mul_lt_mul_right _ (mul_pos V.z_pos (one_pos.trans V.δ1)).le
  have hh : V.width < V.δ := sub_lt_self _ one_pos
  linarith only [h,he,H.unit_profit,
    mul_lt_mul_of_pos_left hh (mul_pos (mul_pos V.shareA_pos V.z_pos) (sub_pos.mpr V.oneK))]

end Secant

end SPR.N9.FreeRate.View
end
