import SPR.N9.PeakGap.Raw

/-!
# The physical threshold at the first upper odd root

The threshold uses the inverse extremal price of the actual rows.
The same positive surcharge will be retained at the two early contacts.
-/

noncomputable section
namespace SPR.N9.RootFee
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

def price := inverseMax M * (17 / 12)

def slow : Prop := h M - e M ≤ price M * (l M - e M)

def bill := 12 / 17 * (RiseData.surcharge M * (I M * η M)) / (z M * R M)

theorem rp : 0 < r M := M.init.trans_lt (ar M)
theorem rz : r M < z M := (rb M).trans (bz M)
theorem sp : 0 < s M := (P_pos M).trans (Ps M)
theorem ze : e M < z M := (eP M).trans (Pz M)
theorem le' : e M < l M := (ze M).trans (zl M)
theorem gap : 0 < z M - P M - R M := by linarith only [total M]

theorem unit (hh : slow M) : 1 < price M := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (le' M)).le
  unfold slow at hh
  linarith only [lh M,hh]

theorem before (hh : slow M) {t : ℝ} (ht : t < e M) :
    h M - t < price M * (l M - t) := by
  have hp := unit M hh
  unfold slow at hh
  linarith only [hh,mul_pos (sub_pos.mpr hp) (sub_pos.mpr ht)]

theorem distance : z M + (e M - η M) < K M := by
  linarith only [odd_cap M,ig M,RiseData.IK M]

theorem even : P M * R M < (z M - P M - R M) * (K M - P M - R M) := by
  have ht := (E M).valid.second
  change z M / K M * (R M / z M * (P M / z M) - (E M).α / z M) <
    (1 + (E M).α / z M - R M / z M - P M / z M) *
      (1 - z M / K M * (R M / z M + P M / z M)) at ht
  rw [show (E M).α = 0 from M.z0,zero_div,add_zero,sub_zero] at ht
  have hz := RiseData.zp M
  have hk : 0 < K M := (E M).kp
  field_simp at ht
  linarith only [ht]

theorem chi : RiseData.chi M * (K M - P M - R M) < I M - z M := by
  have hk : V M 0 * K M < k M := by
    have th : V M 0 * (K M / γ M) < 1 := by
      rw [FifthGain.zero]
      exact (E M).valid.reflect.small
    rw [← mul_div_assoc,div_lt_one (E M).gp] at th
    exact th.trans (gk M)
  have hh : K M - P M - R M < k M - z M := by
    linarith only [PeakChart.origin M,hk]
  have hm := mul_lt_mul_of_pos_left hh (sub_pos.mpr (H M).si)
  rw [RiseData.chi_eq,div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr (RiseData.pk M))]
  have h₁ := mul_pos (sub_pos.mpr (ig M)) (sub_pos.mpr (H M).ik)
  linarith only [hm,h₁]

theorem surcharge :
    z M + (e M - η M) + min ((z M - P M) / 2) (z M - P M - R M) <
      I M * RiseData.surcharge M := by
  have hr := (H M).scale.flip.χp
  have hc := (H M).scale.flip.χu
  change 0 < RiseData.chi M at hr
  change RiseData.chi M < 1 at hc
  have hh := mul_lt_mul_of_pos_left (distance M) hr
  have hl := mul_le_mul_of_nonneg_left
    (min_le_left ((z M - P M) / 2) (z M - P M - R M)) (sub_pos.mpr hc).le
  have hu := mul_le_mul_of_nonneg_left
    (min_le_right ((z M - P M) / 2) (z M - P M - R M)) hr.le
  have hi := RiseData.ip M
  have hz := RiseData.zp M
  rw [RiseData.surcharge,RiseData.delta]
  field_simp
  linarith only [chi M,hh,hl,hu]

theorem fee :
    12 * ((z M + (e M - η M) + min ((z M - P M) / 2) (z M - P M - R M)) * η M) ≤
      17 * bill M * R M * z M := by
  have hz := RiseData.zp M
  have hr := R_pos M
  rw [bill]
  field_simp
  linarith only [mul_lt_mul_of_pos_right (surcharge M) (hr.trans (Rη M))]

end SPR.N9.RootFee
end
