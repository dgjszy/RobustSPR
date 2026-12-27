import SPR.N9.FifthGain.PeakActual
import SPR.N9.FifthGain.Right

/-!
# A dimensionally homogeneous gain bound on both branches

The loss of inverse gain below one costs a difference of products.
The high product uses the fourth weak root and the second true odd root.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9 Chord9.Free

variable (M : Face)

theorem scaled_loss :
    (1 - inverseMax M) * (h M / z M * (h M / z M)) <
      max 0 (s M / z M * (P M / z M) - lost (M := M)) := by
  obtain ⟨q⟩ := Secant.exists_peak M
  have hz : 0 < z M := (E M).ip
  have hk := (zl M).trans (lh M)
  have hp := div_pos (hz.trans hk) hz
  have hi : I M < h M := Secant.hw M
  have hv : 0 < lost (M := M) :=
    mul_pos (sub_pos.mpr (div_lt_div_of_pos_right (lh M) hz))
      (sub_pos.mpr (div_lt_div_of_pos_right hi hz))
  have hh : Chord9.first M * Chord9.second M < s M / z M * (P M / z M) :=
    mul_lt_mul (first_below M) (second_below M).le (right_good M).pos
      ((left_good M).pos.trans (first_below M)).le
  have hg := mul_lt_mul (div_lt_div_of_pos_right ((sz M).trans hk) hz)
    (div_le_div_of_nonneg_right ((E M).si.trans hk).le hz.le)
    (div_pos (P_pos M) hz) hp.le
  exact (gain_gap q.xp q.gap hp (Secant.domain M _) (hh.trans hg) hv (inv_pos M)
    (high_cut q)).trans_le (max_le_max le_rfl (sub_le_sub_right hh.le _))

/-- This bound needs neither a slope sign for ψ nor a sign for 1 − μ. -/
theorem loss :
    (1 - inverseMax M) * (h M * h M) <
      max 0 (s M * P M - (h M - l M) * (h M - I M)) := by
  have hz : 0 < z M := (E M).ip
  have he : lost (M := M) = (h M - l M) * (h M - I M) / (z M * z M) := by
    unfold lost
    rw [← sub_div,← sub_div,div_mul_div_comm]
  have hh := scaled_loss M
  rw [he,div_mul_div_comm,div_mul_div_comm,← sub_div,← mul_div_assoc] at hh
  have hp := mul_pos hz hz
  rcases lt_max_iff.mp hh with ha|hb
  · rw [div_lt_iff₀ hp, zero_mul] at ha
    exact lt_max_of_lt_left ha
  exact lt_max_of_lt_right ((div_lt_div_iff_of_pos_right hp).mp hb)

theorem above_one (ht : s M * P M ≤ (h M - l M) * (h M - I M)) :
    1 < inverseMax M := by
  have hh := loss M
  rw [max_eq_left (sub_nonpos.mpr ht)] at hh
  have hp : 0 < h M := (E M).ip.trans ((zl M).trans (lh M))
  exact sub_neg.mp (neg_of_mul_neg_left hh (mul_pos hp hp).le)

end SPR.N9.FifthGain
end
