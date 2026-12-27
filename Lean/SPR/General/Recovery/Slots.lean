import SPR.General.Recovery.Facing

/-!
# The two residue classes of endpoint gains
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n} {c d : ℝ}

/-- Positions whose lower endpoint occurs in the first facing corner. -/
def firstLower (j : ℕ) : Prop := j % 4 = 0 ∨ j % 4 = 3

instance (i : ℕ) : Decidable (firstLower i) := by unfold firstLower; infer_instance

private theorem coords (K : RawBox n) (i : Fin (n + 1)) :
    (point K (-1) 1).coeff i = (if firstLower i.val then K.lower i else K.upper i) ∧
    (point K 1 (-1)).coeff i = (if firstLower i.val then K.upper i else K.lower i) := by
  apply each_power (P := fun j ↦
    (point K (-1) 1).coeff j = (if firstLower j.val then K.lower j else K.upper j) ∧
    (point K 1 (-1)).coeff j = (if firstLower j.val then K.upper j else K.lower j)) _ _ i
  · intro j
    simp only [point,polynomial_coeff,join_even,select,part]
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h
    · have hi : firstLower (power n 0 j).val := by simp only [firstLower,power]; omega
      rw [if_pos hi,if_pos hi,(Nat.even_iff.mpr h).neg_one_pow]
      constructor <;> ring
    have hi : ¬ firstLower (power n 0 j).val := by simp only [firstLower,power]; omega
    rw [if_neg hi,if_neg hi,(Nat.odd_iff.mpr h).neg_one_pow]
    constructor <;> ring
  intro j
  simp only [point,polynomial_coeff,join_odd,select,part]
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · have hi : ¬ firstLower (power n 1 j).val := by simp only [firstLower,power]; omega
    rw [if_neg hi,if_neg hi,(Nat.even_iff.mpr h).neg_one_pow]
    constructor <;> ring
  have hi : firstLower (power n 1 j).val := by simp only [firstLower,power]; omega
  rw [if_pos hi,if_pos hi,(Nat.odd_iff.mpr h).neg_one_pow]
  constructor <;> ring

/-- Every entry in either class has the same two gain factors, but
their roles interchange on the other class. -/
theorem Gains.arrays (h : Gains K J c d) (i : Fin (n + 1)) :
    J.lower i = (if firstLower i.val then c else d) * K.lower i ∧
    J.upper i = (if firstLower i.val then d else c) * K.upper i := by
  have h₁ := congrArg (fun p : ℝ[X] ↦ p.coeff i) h.minus
  have h₂ := congrArg (fun p : ℝ[X] ↦ p.coeff i) h.plus
  by_cases hi : firstLower i.val <;>
    simp only [coeff_C_mul,(coords K i).1,(coords K i).2,(coords J i).1,(coords J i).2,
      hi,if_true,if_false] at h₁ h₂ ⊢
  · exact ⟨h₁,h₂⟩
  exact ⟨h₂,h₁⟩

private theorem reconstruct {a b : ℝ[X]} (ha : K.Contains a) (hb : J.Contains b)
    (h : ∀ i : Fin (n + 1), b.coeff i = c * a.coeff i) : b = C c * a := by
  ext j
  rw [coeff_C_mul]
  by_cases hj : j ≤ n
  · exact h ⟨j,by omega⟩
  rw [coeff_eq_zero_of_natDegree_lt (hb.1.trans_lt (lt_of_not_ge hj)),
    coeff_eq_zero_of_natDegree_lt (ha.1.trans_lt (lt_of_not_ge hj)),mul_zero]

theorem of_arrays (hc : 0 < c) (hd : 0 < d)
    (h : ∀ i, J.lower i = (if firstLower i.val then c else d) * K.lower i ∧
      J.upper i = (if firstLower i.val then d else c) * K.upper i) :
    Gains K J c d := by
  refine ⟨hc,hd,?_,?_⟩
  · apply reconstruct (point_mem K (by norm_num) (by norm_num))
      (point_mem J (by norm_num) (by norm_num))
    intro i
    by_cases hi : firstLower i.val <;> simp [(coords J i).1,(coords K i).1,(h i).1,(h i).2,hi]
  apply reconstruct (point_mem K (by norm_num) (by norm_num))
    (point_mem J (by norm_num) (by norm_num))
  intro i
  by_cases hi : firstLower i.val <;> simp [(coords J i).2,(coords K i).2,(h i).1,(h i).2,hi]

end
end SPR.General.Recovery
