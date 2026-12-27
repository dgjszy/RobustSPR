import SPR.General.Constant.Closed
import SPR.General.Witness.Robust

/-!
# Exclusion of a zero constant without coefficient sign assumptions
-/

namespace SPR.General.Constant

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- A distinguished closed face of the coefficient simplex. -/
def zero : Restriction where
  test b := b.coeff 0 = 0
  scale b hb c _ := by simp [hb]
  closed m := isClosed_eq (RawBox.continuous_coeff 0) continuous_const

/-- Weak positivity for all actual denominators forces a nonzero constant. -/
theorem nonzero (hr : Rejects K (n + 1) zero) (hs : K.Stable)
    (hb : b ≠ 0) (hd : b.natDegree ≤ n) (hz : b.coeff 0 = 0) :
    ∃ a, K.Contains a ∧ ∃ w : ℝ, w ≠ 0 ∧ ratioRe a b w < 0 := by
  by_contra! hn
  have hw (a : ℝ[X]) (ha : K.Contains a) (w : ℝ) : 0 ≤ Segment.pairing a b w := by
    by_cases he : w = 0
    · simp [he,Segment.pairing,Segment.value,hz]
    have hx := hn a ha w he
    change 0 ≤ (Segment.value b (axis w) / Segment.value a (axis w)).re at hx
    have hp := Segment.value_ne_zero (hs _ ha) (z := axis w) (by simp [axis])
    unfold axis at hx hp
    rw [Segment.real_ratio] at hx
    exact (le_div_iff₀ (Complex.normSq_pos.mpr hp)).mp hx |>.trans'
      (by simp)
  obtain ⟨a,ha,w,ht⟩ := hr _ hb (hd.trans (Nat.le_succ _))
    (Witness.weak_coefficients hs hd hw) hz
  exact ht.not_ge (hw a ha w)

end
end SPR.General.Constant
