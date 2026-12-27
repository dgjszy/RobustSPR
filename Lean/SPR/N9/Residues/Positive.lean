import SPR.General.FiniteContactMoment
import SPR.General.RadiusBound.PartialFractions

/-!
# Positive residues from alternating signs at known sample sites
-/
namespace SPR.N9.Residues
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Filter

/-- The sites are fixed in advance. There is no need to solve for roots of L. -/
structure Alternates {n : ℕ} (x : Fin n → ℝ) (L : ℝ[X]) : Prop where
  mono : StrictMono x
  sign : ∀ i, 0 < (-1 : ℝ) ^ (n - 1 - i.val) * L.eval (x i)

def frac (L A : ℝ[X]) (t : ℝ) := L.eval t / A.eval t

namespace Alternates
variable {n : ℕ} {x : Fin n → ℝ} {L : ℝ[X]} (h : Alternates x L)

theorem monic (x : Fin n → ℝ) :
    nodeProduct x = C (nodeProduct x).leadingCoeff * nodeProduct x := by
  rw [(nodeProduct_monic x).leadingCoeff,map_one,one_mul]

include h

theorem positive (i : Fin n) : 0 < residue (nodeProduct x) L x i := by
  rw [residue,derivative_at_node (monic x),(nodeProduct_monic x).leadingCoeff,one_mul,
    eval_nodeOmit]
  have ht : (-1 : ℝ) ^ (n - 1 - i.val) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← mul_div_mul_left _ _ ht]
  exact div_pos (h.sign i) (signed_nodeDenominator_pos h.mono i)

/-- A local equality suffices, since the sites may include poles between two readings. -/
theorem expansion {k : ℕ} (hd : L.natDegree ≤ n + k) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ ∀ t : ℝ, (∀ i, t ≠ x i) →
    frac L (nodeProduct x) =ᶠ[nhds t]
      (fun z => Q.eval z + ∑ i, residue (nodeProduct x) L x i / (z - x i)) := by
  obtain ⟨Q,hq,he⟩ := partialFraction_polynomial_of_degree
    (nodeProduct_monic x).ne_zero h.mono.injective (monic x)
    (k := k) (B := L) (by simpa using hd)
  refine ⟨Q,hq,?_⟩
  intro t ht
  have hp : (nodeProduct x).eval t ≠ 0 := by
    rw [eval_nodeProduct]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ht i)
  filter_upwards [(nodeProduct x).continuous.continuousAt.eventually_ne hp] with y hy
  exact partialFraction_eval (monic x) he hy
end Alternates

end
end SPR.N9.Residues
