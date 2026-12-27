import SPR.N9.RiseData.Early

/-!
# A common lower bound on the two normalized chord slopes

The difference from the slope at zero is the product of the two
root gaps, divided by a positive low denominator.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

theorem chord {r s c y : ℝ} (hr : r < c) (hs : c < s)
    (hy : 0 < y) (hc : c * y < 1) :
    r + s - c < Chord9.rate y (Secant.pair r s c y) := by
  rw [Chord9.rate,lt_div_iff₀ hy,lt_sub_comm,Secant.pair,div_lt_iff₀ (sub_pos.mpr hc)]
  linarith only [mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs)) (mul_pos hy hy)]

theorem c_price (ht : lifted M) :
    z M * c M - P M * (z M - c M) < c M * R M := by
  have he := (fraction_lt M ht).trans (div_lt_div_of_pos_right (eP M) (zp M))
  have hm : 1 < budget M := by
    apply lt_of_mul_lt_mul_left _ (fp M).le
    have hp := lt_mul_of_one_lt_right (div_pos (P_pos M) (zp M))
      (lt_add_of_pos_right (1:ℝ) (dp M))
    rw [mul_one]
    exact he.trans (hp.trans (cost M ht))
  rw [budget,one_lt_div (mul_pos (zp M) (sub_pos.mpr (R_c M)))] at hm
  linarith only [hm]

theorem first_base (ht : lifted M) :
    fraction M / (1 + P M / z M) < r M / z M + s M / z M - c M / z M := by
  have hr : 0 < r M := M.wp 1 (by decide) (by decide)
  have hz := zp M
  have hc := sub_pos.mpr (cz M)
  have hp := P_pos M
  have hh : c M * R M < r M * s M := by
    linarith only [first_product M ht,mul_lt_mul_of_pos_left (Rη M) (c_pos M)]
  have hs : s M * (s M - c M) < (z M + P M) * (z M - c M) :=
    mul_lt_mul ((sz M).trans (lt_add_of_pos_right _ hp))
      (sub_le_sub (sz M).le le_rfl) (sub_pos.mpr (cs M)) (add_pos hz hp).le
  rw [fraction]
  field_simp
  linarith only [mul_lt_mul_of_pos_right ((c_price M ht).trans hh) (sub_pos.mpr (cs M)),
    mul_lt_mul_of_pos_left hs hr]

theorem first_rate (ht : lifted M) :
    fraction M / (1 + P M / z M) < Chord9.first M :=
  (first_base M ht).trans (chord (Secant.low M).rc (Secant.low M).cs (Secant.pp M _)
    (Secant.Low.prod (Secant.pp M _) (Secant.small M _).le (Secant.low M).ci))

theorem second_rate : b M / z M + delta M < Chord9.second M := by
  have ha : b M / z M + delta M < R M / z M + P M / z M - η M / z M := by
    have hz := zp M
    rw [delta]
    field_simp
    linarith only [bR M,eP M]
  exact ha.trans (chord (Secant.low M).RH (Secant.low M).HP (Secant.pp M _)
    (Secant.Low.prod (Secant.pp M _) (Secant.small M _).le (Secant.low M).hi))

end SPR.N9.RiseData
end
