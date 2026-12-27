import SPR.N9.Trident.Upper

/-!
# Paying the quartic term of the ordinary even width
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


variable {B : Data}

/-- Common positive divisor on the last gap. -/
def divisor (B : Data) (t : ℝ) := (t - B.r) * (t - B.s) * (t - B.h) * t ^ 4

theorem wp {t : ℝ} (hh : B.h < t) : 0 < divisor B t :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr (B.ra.trans (B.ax.trans (B.xy.trans
    (B.yh.trans hh))))) (sub_pos.mpr (B.sv.trans (B.vh.trans hh)))) (sub_pos.mpr hh))
      (pow_pos (B.hpos.trans hh) _)

theorem cost (A : Upper B) {t : ℝ} (hh : B.h < t) (hl : t < B.l) :
    divisor B t * (e B * (B.l - t)) ≤ B.q t := by
  have ht := B.hpos.trans hh
  have h₁ : B.E.coeff 4 * t ^ 4 ≤ B.E.eval t := by
    rw [eval_eq_sum_range' (n := 5) (by have := A.ed; omega)]
    exact Finset.single_le_sum (f := fun i => B.E.coeff i * t ^ i)
      (fun i _ => mul_nonneg (B.ew.coeff i) (pow_nonneg ht.le _))
        (by decide : 4 ∈ Finset.range 5)
  have h₂ := mul_pos (mul_pos (sub_pos.mpr (B.ra.trans (B.ax.trans (B.xy.trans
    (B.yh.trans hh))))) (sub_pos.mpr (B.sv.trans (B.vh.trans hh)))) (sub_pos.mpr hh)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_pos (mul_pos B.dp h₂) (sub_pos.mpr hl)).le
  have h₄ := B.right t ht
  unfold Layout.X at h₄
  unfold divisor e Data.q
  linarith only [h₃,h₄]

end
end SPR.N9.Trident

