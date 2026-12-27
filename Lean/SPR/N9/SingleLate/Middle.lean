import SPR.N9.SingleEnclosure.Fourth
import SPR.N9.SingleLate.Refund

/-!
# The test-point charge for an interior reading

Multiplication by the true positive gap precedes replacing either
factor of the denominator.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {t : Layout} {v : State} {f : Early} {w : Fourth}
variable {y k step : ℕ}

theorem interior (u : Laws t) {y : ℝ} (hs : t.s < y) (hi : y < t.i) :
    (1 - y * t.I) * ((y - t.r) * (y - t.s)) ≤
      t.μ * (t.recovery y * ((1 - y * t.D) / (1 - y * (1 / t.h)))) * (y - t.c) * (y - 1) := by
  have hp := gap_pos (t.sp.trans hs) hi (gap_h t).le
  apply (mul_le_mul_iff_left₀ hp).mp
  refine le_trans ?_ (le_of_eq (show t.μ * (y - t.c) * (y - 1) * t.recovery y * (1 - y * t.D) =
      _ by
        rw [mul_one_div] at hp
        field_simp))
  linarith only [u.middle y hs hi]

def compareD (v : State) (f : Early) (w : Fourth) (y k step : ℕ) :=
  inc (mulU (post w.mass (costU' v f y k) (y - f.c)) (y - scale)) (mulD (y - w.R) step)

theorem compare_le (u : Laws t) (a : Fits v t) (h : First f t) (e : Second w t)
    (hh : val k ≤ t.H) (hstep : val step ≤ val y - t.s)
    (hs : t.s < val y) (hi : val y < t.i) (he : 0 < val (denD v y k)) :
    val (compareD v f w y k step) ≤ val y * t.I := by
  have hp := t.sp.trans hs
  have hl := cost_le a h hh hs hi he
  have hd := diff_lower (le_refl (val y)) e.R ((t.rw.trans t.ws).trans hs).le
  have h₁ := mul_le_mul_of_nonneg_left hl t.mp.le
  have h₂ := h₁.trans (prod_upper e.mass (le_refl _) (nn _))
  have h₃ := prod_upper h₂ (diff_upper (le_refl (val y)) h.c) (sub_pos.mpr (t.cs.trans hs)).le
  have h₄ := prod_upper h₃ (diff_upper (le_refl (val y)) unit.le) (sub_pos.mpr (t.ws.trans hs)).le
  apply SingleBill.inc_le (mul_pos hp t.Ip).le
  exact (mul_le_mul_of_nonneg_left (prod_lower hd hstep) (gap_pos hp hi le_rfl).le).trans
    ((interior u hs hi).trans h₄)

end SPR.N9.SingleLate
end
