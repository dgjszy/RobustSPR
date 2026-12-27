import SPR.N9.RootFee.Base

/-!
# Taking the third reading at the true first odd root

When the price pays for the high quotient at e the two gap lengths
must be separated. The remaining strict estimate includes both gaps.
-/

noncomputable section
namespace SPR.N9.RootFee
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

theorem push (hh : slow M) {m : ℝ} (hm : 0 < m)
    (ht : (u M - R M) * (u M - P M) ≤ m * (u M - c M) * (u M - e M)) :
    z M * (z M - e M) < (z M - r M) * m * (s M - e M) := by
  have hv := PeakChart.cut (rp M) (rc M) (cu M) (us M) (sz M) (zl M)
    (lh M) (eu M) hm (strengthen M).1 ht (PeakChart.third_row M)
  have he := sub_pos.mpr ((eP M).trans (Ps M))
  have hl := sub_pos.mpr (le' M)
  have hr := sub_pos.mpr ((rc M).trans (RiseData.cs M))
  have h₁ := mul_pos (zero_lt_one.trans (unit M hh)) hl
  change price M * _ * _ * _ < _ at hv
  have h₂ : s M * (z M - e M) < (s M - r M) * m * (s M - e M) := by
    apply lt_of_mul_lt_mul_left _ h₁.le
    unfold slow at hh
    linarith only [hv,mul_le_mul_of_nonneg_left hh (mul_pos (mul_pos hr hm) he).le]
  apply lt_of_mul_lt_mul_left _ (sp M).le
  linarith only [mul_lt_mul_of_pos_left h₂ (RiseData.zp M),
    mul_pos (mul_pos (rp M) (sub_pos.mpr (sz M))) (mul_pos hm he)]

theorem third (hh : slow M) :
    z M * (2 * P M - c M - e M) * (z M - e M) <
    (z M - r M) * (P M - R M) * (s M - e M) := by
  have hc := cP M
  have he := eP M
  have hs := sub_pos.mpr ((eP M).trans (Ps M))
  have hg : 0 < 2 * P M - c M - e M := by linarith only [hc,he]
  have ht : 2 * P M - c M - e M < P M - R M := by
    by_contra! h
    have hv := push M hh one_pos
      (PeakChart.overlap hc he (Pu M) (by linarith only [h]))
    linarith only [hv,mul_pos (RiseData.zp M) (sub_pos.mpr (sz M)),mul_pos (rp M) hs]
  have hm := PeakChart.separate (u := u M) hc he (d := 0) le_rfl
    (by simpa using ht) (by
      rw [add_zero,zero_pow (by decide),zero_mul]
      have h₁ := sub_pos.mpr ht
      have h₂ := sub_pos.mpr hc
      have h₃ := sub_pos.mpr he
      positivity)
  rw [add_zero] at hm
  have hv := push M hh (div_pos (hg.trans ht) hg) hm
  rw [← mul_div_assoc,div_mul_eq_mul_div,lt_div_iff₀ hg] at hv
  linarith only [hv]

end SPR.N9.RootFee
end
