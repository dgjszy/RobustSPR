import SPR.N9.SingleEnclosure.Arc
import SPR.N9.SingleEnclosure.Rules

/-!
# The smaller quadratic root bounds the early ratio
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleCalc SingleScale Dyadic WindowProof
variable {t : Layout} {g d : ℕ} (h : Laws t)
include h

theorem pressure_lt : t.q * t.s < 1 :=
  h.pressure.span.trans (by nlinarith only [t.bp,t.bw])

theorem radicand (hg : 1 ≤ val g) (hs : val g ≤ t.s)
    (hd : val d ≤ t.σ * (1 - t.η)) :
    val d * (1 - t.q) < (1 - Real.sqrt (val g) * Real.sqrt t.q)^2 := by
  have he : (Real.sqrt (val g) * Real.sqrt t.q)^2 = val g * t.q := by
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hg),Real.sq_sqrt t.qp.le]
  exact ((mul_le_mul_of_nonneg_right hd (sub_pos.mpr t.q1).le).trans_lt
    (relaxed h t.qp.le le_rfl hs)).trans_le (arc t.bp he)

theorem upper_q (hg : 1 ≤ val g) (hs : val g ≤ t.s)
    (hd : val d ≤ t.σ * (1 - t.η)) :
    t.q ≤ val (sqU (divU (rootU g - rootD (mulD d (g - scale + d))) (g + d))) := by
  have hp := positive_one hg
  have hr : val g * t.q < 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hs t.qp.le).trans_lt (pressure_lt h)
  have hh := invert hg t.qp.le t.q1 (nn d) hr (radicand h hg hs hd)
  have hu := hd.trans ((mul_le_of_le_one_right t.sigp.le (sub_le_self _ t.ep.le)).trans h.σ1.le)
  have hk : val d * (val g - 1 + val d) ≤ val g := by
    exact (mul_le_mul_of_nonneg_left (by linarith only [hu]) (nn d)).trans
      (mul_le_of_le_one_left hp.le hu)
  have hbot := add_pos_of_pos_of_nonneg hp (nn d)
  apply hh.trans
  apply sqH _ (div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hk)) hbot.le)
  have hj := addL (diff_lower (le_refl (val g)) unit.ge hg) (le_refl (val d))
  exact ratio_upper (diff_upper (root_upper _) (rootL (prod_lower le_rfl hj)))
    (sum g d).le ((sum g d).symm ▸ hbot)

end SPR.N9.SingleEnclosure
end
