import SPR.N8.Tail56.Rows

/-!
# Averaging the pair inequalities with the actual coefficient shares
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

variable {b : Bool} {z w k γ η H : ℝ}

/-- The width in the two contacts is the same, so each pair receives
the product of its two shares. -/
theorem blend (ha : ∀ i, 0 ≤ A b z w k i) (hr : ∀ i j, 0 ≤ row b z w k γ i j)
    (u : Fin 5 → ℝ) (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, u i = 1)
    (hm : ∑ i, u i * (i.val : ℝ) = η) (hh : 0 ≤ H) (hl : H * (γ + η) ≤ 1) :
    0 ≤ ∑ i, u i * (A b z w k i + H * B b z w k i) := by
  have hp : 0 ≤ ∑ i, ∑ j, u i*u j*row b z w k γ i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hu i) (hu j)) (hr i j)
  have he (i : Fin 5) :
      ∑ j, u i*u j*row b z w k γ i j =
      u i*((γ+η)*A b z w k i+B b z w k i)+
      u i*(γ+(i.val : ℝ))*(∑ j, u j*A b z w k j)+u i*(∑ j, u j*B b z w k j) := by
    calc
      _ = ∑ j, ((u i*γ*A b z w k i+u i*B b z w k i)*u j+
          u i*A b z w k i*(u j*(j.val : ℝ))+
          u i*(γ+(i.val : ℝ))*(u j*A b z w k j)+u i*(u j*B b z w k j)) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold row
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
        simp only [← Finset.mul_sum,ht,hm]
        ring
  simp_rw [he] at hp
  have hs : (∑ i, u i*(γ+(i.val : ℝ))) = γ+η := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,ht,hm,one_mul]
  have hn : 0 ≤ ∑ i, u i*A b z w k i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (ha i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hs,
    ← Finset.sum_mul,ht] at hp
  simp only [mul_add,Finset.sum_add_distrib] at hp ⊢
  have fold (v : ℝ) : (∑ i, u i*(v*A b z w k i)) = v*(∑ i, u i*A b z w k i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have foldB : (∑ i, u i*(H*B b z w k i)) = H*(∑ i, u i*B b z w k i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [fold] at hp
  rw [foldB]
  linarith only [mul_nonneg hh hp,mul_le_mul_of_nonneg_right hl hn]

end Price

end
end SPR.N8.Tail56
