import SPR.N9.RiseData.Range

/-!
# Two independent bounds on the same odd shift

The first uses the reflected even price. The second uses the original
odd second coefficient, with the near and far roots in their actual order.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

def chi := (H M).scale.flip.χ

theorem kp : 0 < k M := (H M).kp
theorem pk : p M < k M := (H M).si.trans (H M).ik

theorem chi_eq : chi M = (I M - p M) / (k M - p M) := by
  have hk := kp M
  have hi := ip M
  have h := sub_pos.mpr (pk M)
  have he : 1 - I M / k M * (p M / I M) = (k M - p M) / k M := by
    field_simp
  change (I M / k M - I M / k M * (p M / I M)) /
    (1 - I M / k M * (p M / I M)) = _
  rw [he]
  field_simp

theorem limit_k : V M 0 * I M < k M := by
  have h₀ : V M 0 * (K M / γ M) < 1 := by
    rw [FifthGain.zero]
    exact (E M).valid.reflect.small
  rw [← mul_div_assoc,div_lt_one (E M).gp] at h₀
  exact (mul_lt_mul_of_pos_left (IK M) (zero_lt_one.trans (unit_price M))).trans
    (h₀.trans (gk M))

theorem first :
    chi M * (V M 0 - z M / I M) ≤ 1 - z M / I M := by
  have hi := ip M
  have hk := sub_pos.mpr (pk M)
  rw [chi_eq]
  field_simp
  linarith only [mul_lt_mul_of_pos_left (limit_k M) (sub_pos.mpr (zI M)),
    mul_pos (mul_pos (sub_pos.mpr (ig M)) hi) (sub_pos.mpr (unit_price M))]

theorem raw_odd :
    (e M - η M) * (k M - e M) <
      (I M - p M) * (k M - p M - (e M - η M)) := by
  have ht := (H M).valid.second
  change I M / k M * (e M / I M * (p M / I M) - η M / I M) <
    (1 + η M / I M - e M / I M - p M / I M) *
      (1 - I M / k M * (e M / I M + p M / I M)) at ht
  have hk := kp M
  have hi := ip M
  field_simp at ht
  linarith only [ht]

theorem shrink :
    chi M * ((e M - η M) * (I M - P M)) < (I M - z M) * (I M - z M - (e M - η M)) := by
  have h₁ : (e M - η M) * (I M - P M) <
      (I M - p M - (e M - η M)) * (k M - p M) := by
    linarith only [raw_odd M,mul_pos (sub_pos.mpr (ηe M)) (sub_pos.mpr (eP M))]
  have hh := mul_lt_mul_of_pos_left h₁ (sub_pos.mpr (H M).si)
  have he := sub_lt_sub_left (ig M) (I M)
  have ht := mul_lt_mul he (sub_le_sub he.le le_rfl) (sub_pos.mpr (odd_cap M))
    (sub_pos.mpr (zI M)).le
  rw [chi_eq,div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr (pk M))]
  linarith only [hh,mul_lt_mul_of_pos_right ht (sub_pos.mpr (pk M))]

theorem second :
    chi M * (z M / I M * delta M * (1 - P M / z M * (z M / I M))) ≤
      (1 - z M / I M) * (1 - z M / I M - delta M * (z M / I M)) := by
  have hi := ip M
  have hz := zp M
  rw [delta]
  field_simp
  linarith only [shrink M]

end SPR.N9.RiseData
end
