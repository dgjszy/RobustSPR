import SPR.N9.PeakReserve.Physical

/-!
# Both terminal distances in the intercept loss

The inverse maximizing row lies beyond k. The other endpoint of the
chord lies beyond h. This gives a product with two distinct lengths.
-/

noncomputable section
namespace SPR.N9.ThirdFloor
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)
open Chord9 Secant

theorem before : h M < k M :=
  (Descent.fifthRow M).weak.trans ((Descent.fifth_lt M).trans (gk M))

theorem after {M : Face} (q : Peak M) : k M < PeakChart.T q := by
  have ht : k M / M.t 6 < 1 := (frame M).last
  exact ((div_lt_one (Pencil.tp M 6 (by decide))).mp ht).trans_le
    (M.strict.monotone q.hj)

theorem before_pos {M : Face} (q : Peak M) : k M / z M * q.x < 1 := by
  rw [Peak.x,scaled]
  exact (div_lt_one (PeakChart.tp q)).mpr (after q)

theorem intercept {M : Face} (q : Peak M) :
    1 - inverseMax M < Chord9.first M * second M * q.x * y M := by
  have hx := sub_pos.mpr (domain M (row M q.j q.hj))
  have hy := sub_pos.mpr (domain M (Descent.fifthRow M))
  have hv : 0 < lost (M := M) :=
    mul_pos (sub_pos.mpr (PeakReserve.lt₁ M)) (sub_pos.mpr (PeakReserve.lt₂ M))
  have hn := mul_pos (mul_pos q.xp (pp M (Descent.fifthRow M))) hv
  have hw := mul_pos (inv_pos M) (div_pos hn (mul_pos hx hy))
  change 0 < inverseMax M * (q.x * y M * lost (M := M) /
    ((1 - w M 5 / i M * q.x) * (1 - w M 5 / i M * y M))) at hw
  linarith only [hw,high_cut q]

theorem product_loss :
    (1 - inverseMax M) * (h M / z M) * (k M / z M) < Chord9.first M * second M := by
  obtain ⟨q⟩ := exists_peak M
  have hp := PeakReserve.tp M
  have hk := div_pos (RiseData.kp M) (RiseData.zp M)
  have hu := mul_pos (left_good M).pos (right_good M).pos
  have he := mul_lt_of_lt_one_left (mul_pos hp (pp M (Descent.fifthRow M))) (before_pos q)
  have he' := mul_lt_mul_of_pos_left (he.trans (domain M (Descent.fifthRow M))) hu
  change Chord9.first M * second M * (k M / z M * q.x * (h M / z M * y M)) <
    Chord9.first M * second M * 1 at he'
  linarith only [he',mul_lt_mul_of_pos_right (intercept q) (mul_pos hp hk)]

theorem bound :
    (1 - inverseMax M) * h M * k M < z M * P M := by
  have hz := RiseData.zp M
  have hh : Chord9.first M < 1 := (first_below M).trans (low M).si
  have hv : Chord9.first M * second M < P M / z M :=
    (mul_lt_of_lt_one_left (right_good M).pos hh).trans (second_below M)
  have ht := (product_loss M).trans hv
  field_simp at ht
  linarith only [ht]

theorem loss :
    (1 - inverseMax M) * (h M / z M)^2 < 1 := by
  have hp := PeakReserve.tp M
  have hv := mul_lt_of_lt_one_left (right_good M).pos ((first_below M).trans (low M).si)
  have ht := (product_loss M).trans (hv.trans ((second_below M).trans (low M).pi))
  rcases le_total (inverseMax M) 1 with hh|hh
  · rw [sq,← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (before M).le (RiseData.zp M).le)
      (mul_nonneg (sub_nonneg.mpr hh) hp.le)) ht
  exact lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (sq_nonneg _)) one_pos

end SPR.N9.ThirdFloor
end
