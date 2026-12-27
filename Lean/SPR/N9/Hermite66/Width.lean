import SPR.N9.Hermite66.Linearity
import SPR.N9.Hermite66.Match

/-!
# Summing against the original nonnegative width coefficients
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

variable (s t : Bool) (hs : s = true → 5*L.c ≤ 2*L.H)
  {r z : ℝ} (hr : r ≤ L.u) (hz : z ≤ L.v)

include hs hr hz

theorem single_bound (i : Fin 5) :
    L.testMap s t (L.basis i 0 0) ≤ L.testMap s t (X^i.val * (X-C r) * (X-C z)) := by
  have h : X^i.val * (X-C r) * (X-C z) = L.basis i 0 0 +
      (L.u-r) • L.basis i 1 0 + (L.v-z) • L.basis i 0 1 +
      ((L.u-r)*(L.v-z)) • L.basis i 1 1 := by
    simp only [basis,← C_mul',map_sub,map_mul,Nat.sub_zero,Nat.sub_self,pow_zero,pow_one]
    ring
  rw [h,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  have ht (j k : Fin 2) : 0 ≤ L.testMap s t (L.basis i j k) :=
    L.basis_nonneg i j k s t hs
  simp only [smul_eq_mul]
  have hd := sub_nonneg.mpr hr
  have he := sub_nonneg.mpr hz
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (mul_nonneg hd (ht 1 0))) (mul_nonneg he (ht 0 1)))
    (mul_nonneg (mul_nonneg hd he) (ht 1 1))

theorem single (i : Fin 5) :
    0 ≤ L.testMap s t (X^i.val * (X-C r) * (X-C z)) :=
  (L.basis_nonneg i 0 0 s t hs).trans (L.single_bound s t hs hr hz i)

theorem combined {E : ℝ[X]} (hE : Width E) :
    0 ≤ L.residual s t (E * (X-C r) * (X-C z)) := by
  change 0 ≤ L.testMap s t _
  rw [E.as_sum_range_C_mul_X_pow' (n := 5) (Nat.lt_succ_of_le hE.degree),
    Finset.sum_mul,Finset.sum_mul,map_sum]
  apply Finset.sum_nonneg
  intro i hi
  rw [mul_assoc,mul_assoc,← mul_assoc (X^i),C_mul',map_smul,smul_eq_mul]
  exact mul_nonneg (hE.coeff i) (L.single s t hs hr hz ⟨i,Finset.mem_range.mp hi⟩)

end Window

end
end SPR.N9.Hermite66
