import SPR.N9.LowWindow.Pole

/-!
# A common minimum demand for two independent price bounds

The same ratio of the two low readings can be tested against both
the linear saving and the square saving. A negative demand costs zero.
-/

noncomputable section
namespace SPR.N9.LowWindow

def Chart.q (v : Chart) := max 0 ((v.t - v.W) / (1 - v.t))

theorem Chart.qp (v : Chart) : 0 ≤ v.q := le_max_left _ _

theorem Chart.demand (v : Chart) : v.t ≤ v.W + (1 - v.t) * v.q := by
  have he : (v.t - v.W) / (1 - v.t) ≤ v.q := le_max_right _ _
  rw [div_le_iff₀ (sub_pos.mpr v.tu)] at he
  linarith only [he]

open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem q_le {Q : ℝ} (hp : 0 ≤ Q)
    (hs : SecantCap.target M * (1 - SecantCap.share M) < (1 - SecantCap.target M) *
      (Q + SecantCap.share M * ((l M - e M) / (l M - r M)))) :
    (chart M).q ≤ Q := by
  have hr := ((rb M).trans (bR M)).trans (R_e M)
  have hh := sub_pos.mpr ((RootFee.rz M).trans (zl M))
  have hu : (l M - e M) / (l M - r M) ≤ 1 :=
    (div_le_one hh).mpr (sub_le_sub_left hr.le _)
  have ht := sub_pos.mpr (chart M).tu
  rw [target] at ht
  have hw := mul_le_of_le_one_right (SecantCap.wp M).le hu
  have hn := mul_le_mul_of_nonneg_left hw ht.le
  rw [Chart.q,target,weak,max_le_iff,div_le_iff₀ ht]
  exact ⟨hp, by linarith only [hs,hn]⟩

theorem q_linear : (chart M).q ≤ EarlyCharge.price M :=
  q_le M (EarlyCharge.price_nonneg M) (SecantCap.split M)

theorem q_square : (chart M).q ≤ SecantCap.reserve M := by
  apply q_le M (SecantCap.reserve_nonneg M)
  have ht := SecantCap.paired M
  have ha := sub_pos.mpr (sz M)
  have hb := sub_pos.mpr ((RiseData.cs M).trans (sz M))
  have hc := sub_pos.mpr (RootFee.rz M)
  have hd := sub_pos.mpr ((RootFee.rz M).trans (zl M))
  have he := sub_pos.mpr (RootFee.ze M)
  rw [SecantCap.target,SecantCap.share]
  field_simp at ht ⊢
  linarith only [ht]

theorem capped : (chart M).q * (chart M).θ * (chart M).P < 1 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (q_linear M) (chart M).θp.le) (chart M).Pp.le)
  change EarlyCharge.price M * (inverseMax M * (17 / 12)) * (P M / z M) < 1
  have hz := RiseData.zp M
  field_simp
  linarith only [ThirdFloor.price_cap M]

theorem invoice :
    (chart M).q * (chart M).θ * (chart M).N =
      (chart M).q * ResiduePair.S M / z M := by
  rw [mass,← mul_div_assoc,mul_assoc]
  rfl

theorem linear :
    (chart M).q * (chart M).θ * (chart M).N ≤
      ((chart M).L - (chart M).s) * (chart M).S := by
  rw [invoice,saved]
  change _ ≤ (l M / z M - s M / z M) * _
  rw [← sub_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((le_div_iff₀ (ResiduePair.charged M)).mp (q_linear M)) (RiseData.zp M).le

theorem square :
    (chart M).q * (chart M).θ * (chart M).N * ((chart M).L - (chart M).s) ≤
      PeakReserve.cost (((chart M).L - (chart M).s)^2) (chart M).D := by
  have h₁ := (le_div_iff₀ (ResiduePair.charged M)).mp (q_square M)
  have hd := SecantCap.distance M
  have hz := RiseData.zp M
  have h₂ := mul_le_mul_of_nonneg_right h₁ hd.le
  rw [SecantCap.remainder] at h₂
  have h₃ : (chart M).L - (chart M).s = (l M - s M) / z M := (sub_div _ _ _).symm
  rw [invoice,h₃,late,div_mul_div_comm,← sq,div_pow,
    PeakReserve.homogeneous hz (sq_nonneg _) (high_pos M).le]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  convert h₂ using 1
  field_simp

end SPR.N9.LowWindow
end
