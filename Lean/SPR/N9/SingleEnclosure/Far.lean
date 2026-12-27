import SPR.N9.SingleEnclosure.UpperQ

/-!
# Holding the lower value of q fixed in the chord

This is separate from the upper bound on q. It controls both the
upper endpoint of σ and the lower endpoint of η.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale SingleCalc Dyadic WindowProof
variable {t : Layout} {q g : ℕ} (h : Laws t)
include h

theorem root_before (hq : val q ≤ t.q) (hg : val g ≤ t.s) :
    val (rootD (mulD q g)) < t.b := by
  have hf := rootL (prod_lower hq hg)
  exact hf.trans_lt ((Real.sqrt_lt' t.bp).mpr h.pressure.span)

theorem far (hq : val q ≤ t.q) (hg : val g ≤ t.s) :
    t.σ * (1 - t.η) ≤ val (divU (sqU (scale - rootD (mulD q g))) (scale - q)) := by
  have hz := relaxed h (nn q) hq (le_refl t.s)
  have hr := Real.sq_sqrt (mul_nonneg t.sp.le (nn q))
  have ht := hz.trans_le (arc t.bp hr)
  have hp : Real.sqrt (t.s * val q) < 1 := by
    have hh := (mul_le_mul_of_nonneg_right hq t.sp.le).trans_lt (pressure_lt h)
    rw [mul_comm]
    simpa using Real.sqrt_lt_sqrt (mul_nonneg (nn q) t.sp.le) hh
  have hh : val (rootD (mulD q g)) ≤ Real.sqrt (t.s * val q) := by
    rw [mul_comm]
    exact rootL (prod_lower le_rfl hg)
  have hv := sub_pos.mpr (hq.trans_lt t.q1)
  refine ((le_div_iff₀ hv).mpr ht.le).trans ?_
  exact ratio_upper (sqH (diff_upper unit.ge hh) (sub_pos.mpr hp).le)
    (comp (hq.trans t.q1.le)).le (by rwa [comp (hq.trans t.q1.le)])

end SPR.N9.SingleEnclosure
end
