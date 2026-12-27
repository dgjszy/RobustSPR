import SPR.N9.Residues.Slope

/-!
# Two negative functionals certified by actual signed readings
-/
namespace SPR.N9.Residues
noncomputable section

open Polynomial SPR.General.RadiusBound

namespace Alternates
variable {n : ℕ} [NeZero n] {x : Fin n → ℝ} {L : ℝ[X]} (h : Alternates x L)
include h

/-- The pole contributions to the derivative all have the same sign. -/
theorem decreasing (hd : L.natDegree ≤ n) {a : ℝ} (ha : ∀ i, a ≠ x i) :
    deriv (frac L (nodeProduct x)) a < 0 := by
  obtain ⟨Q,hq,hf⟩ := h.expansion (k := 0) hd
  rw [read_slope ha (hf a ha),slope,eq_C_of_natDegree_le_zero hq,derivative_C,
    eval_zero,zero_add]
  exact Finset.sum_neg (fun i _ => div_neg_of_neg_of_pos (neg_neg_of_pos (h.positive i))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (ha i)))) Finset.univ_nonempty

/-- This sign remains strict even if several sites lie between the two arguments. -/
theorem third_neg (hd : L.natDegree ≤ n + 2) {a b : ℝ} (hab : a < b)
    (ha : ∀ i, a ≠ x i) (hb : ∀ i, b ≠ x i) :
    third a b (frac L (nodeProduct x)) < 0 := by
  obtain ⟨Q,hq,hf⟩ := h.expansion hd
  let r := residue (nodeProduct x) L x
  have ht := Finset.sum_neg (s := Finset.univ)
    (f := fun i => (b - a) * (-r i / (a - x i) ^ 2 + -r i / (b - x i) ^ 2) -
      2 * (r i / (b - x i) - r i / (a - x i)))
    (fun i _ => third_pole (ha i) (hb i) hab (h.positive i)) Finset.univ_nonempty
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,r] at ht
  rw [third,read_slope ha (hf a ha),read_slope hb (hf b hb),
    (hf b hb).eq_of_nhds,(hf a ha).eq_of_nhds]
  linarith only [ht,quadratic (a := a) (b := b) hq]
end Alternates

end
end SPR.N9.Residues
