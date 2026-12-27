import SPR.N6.Two.Rows
import SPR.General.Constant.Zero

/-!
# Extra degree exclusion for all nonnegative vectors with zero constant
-/

namespace SPR.N6.Two

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

private theorem mass (hb : b ≠ 0) (hd : b.natDegree ≤ 7) (hn : ∀ i, 0 ≤ b.coeff i) :
    0 < ∑ i ∈ Finset.range 8, b.coeff i := by
  apply Finset.sum_pos' (fun i _ ↦ hn i)
  refine ⟨b.natDegree,Finset.mem_range.mpr (by omega),?_⟩
  exact (hn _).lt_of_ne (leadingCoeff_ne_zero.mpr hb).symm

set_option maxHeartbeats 800000 in
-- Six exact rows leave a single coefficient sign to use in the final separation.
/-- The final node controls the extra highest term. -/
theorem impossible (hb : b ≠ 0) (hd : b.natDegree ≤ 7) (hn : ∀ i, 0 ≤ b.coeff i)
    (hz : b.coeff 0 = 0)
    (hw : ∀ a, box.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w) : False := by
  have p := read hd hz hw true false (1 / 1000) (by norm_num)
  have q := read hd hz hw true false (1001 / 1000) (by norm_num)
  have r := read hd hz hw true true (5999 / 1000) (by norm_num)
  have s := read hd hz hw false true (128001 / 1000) (by norm_num)
  have t := read hd hz hw false false (132999 / 1000) (by norm_num)
  have u := read hd hz hw true false 1000000 (by norm_num)
  have hm := mass hb hd hn
  simp [row,corner] at p q r s t u
  norm_num [Finset.sum_range_succ,hz] at hm p q r s t u
  linarith only [hm,p,q,r,s,t,u,hn 6]

/-- A physical six-row witness with no auxiliary degree restriction below seven. -/
theorem rejects : General.Constant.Rejects box 7 General.Constant.zero := by
  intro b hb hd hn hz
  by_contra! hw
  exact impossible hb hd hn hz hw

end
end SPR.N6.Two
