import SPR.N9.Bend.Odd
import SPR.N9.Bend.Lower

/-!
# Two constraints on the same odd width in the original coordinates
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


theorem comparison_high :
    L.latePart L.ξ * (L.h - L.A) ^ 2 < L.latePart L.A * (L.h - L.ξ) ^ 2 := by
  have hh (x : ℝ) (hx : L.h < x) :
      (x - L.ξ) * (L.h - L.A) < (x - L.A) * (L.h - L.ξ) := by
    linarith only [mul_pos (sub_pos.mpr L.ξA) (sub_pos.mpr hx)]
  have h := mul_lt_mul (hh _ L.hL) (hh _ (L.hL.trans L.Lo)).le
    (mul_pos (sub_pos.mpr (L.ξA.trans L.Ao)) (sub_pos.mpr L.Ah))
    (mul_pos (sub_pos.mpr L.AL) (sub_pos.mpr (L.ξA.trans L.Ah))).le
  unfold latePart
  linarith only [h]

/-- First inequality of (1536) before the descending change of coordinate. -/
theorem true_root :
    L.core L.A * (L.h - L.A) ^ 2 * L.ξ ^ 4 < L.core L.ξ * (L.h - L.ξ) ^ 2 * L.A ^ 4 := by
  have h := L.fourth_power
  rw [L.odd_A,L.odd_ξ] at h
  have hh := mul_lt_mul_of_pos_left L.comparison_high (mul_pos (mul_pos L.νp L.early_p)
    (pow_pos L.Ap 4))
  apply lt_of_mul_lt_mul_left _ (mul_pos L.νp L.late_p).le
  linarith only [hh,mul_le_mul_of_nonneg_right h (sq_nonneg (L.h - L.A))]

theorem AN : L.A < L.N := L.ok.upper true true (by decide)
theorem AW : L.A < L.W₄ := L.ok.upper true true (by decide)
theorem θp : 0 < L.θ := L.ok.top true true

theorem top_read (t : ℝ) :
    L.H₁.eval t = L.θ * (L.ξ - t) * (L.A - t) * (L.N - t) * (L.W₄ - t) := by
  rw [H₁,L.ok.edge_eval]
  change L.θ * ((t - L.ξ) * (t - L.A) * (t - L.N) * (t - L.W₄)) = _
  ring

/-- This estimate only needs the ordinary odd width to be nondecreasing. -/
theorem low_cost :
    L.H₁.eval L.a * (L.η - L.a) * (L.A - L.a + (L.ξ - L.η)) <
      L.H.eval L.a * (L.ξ - L.a) * (L.A - L.a) := by
  have hu : L.H₁.eval L.a - L.H.eval L.a ≤ L.H₁.eval L.η := by
    have hm := L.ok.width_mono true L.ap L.aη.le
    rw [Data.W,eval_sub,eval_sub,L.ok.root true false 0,sub_zero] at hm
    exact hm
  have ht : L.H₁.eval L.η * (L.ξ - L.a) * (L.A - L.a) <
      L.H₁.eval L.a * (L.ξ - L.η) * (L.A - L.η) := by
    have hA := L.ηξ.trans L.ξA
    have hl := mul_lt_mul (sub_lt_sub_left L.aη L.N) (sub_lt_sub_left L.aη L.W₄).le
      (sub_pos.mpr (hA.trans L.AW)) (sub_pos.mpr (L.aA.trans L.AN)).le
    rw [L.top_read,L.top_read]
    have hp := mul_pos (mul_pos (mul_pos (mul_pos L.θp (sub_pos.mpr L.aξ))
      (sub_pos.mpr L.aA)) (sub_pos.mpr L.ηξ)) (sub_pos.mpr hA)
    convert mul_lt_mul_of_pos_left hl hp using 1 <;> ring
  have hv := mul_le_mul_of_nonneg_right hu (mul_pos (sub_pos.mpr L.aξ) (sub_pos.mpr L.aA)).le
  linarith only [ht,hv]

end Fan

end
end SPR.N9.Bend

