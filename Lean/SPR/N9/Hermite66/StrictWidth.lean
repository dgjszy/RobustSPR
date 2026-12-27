import SPR.N9.Hermite66.Strict

/-!
# The strict second difference uses one positive coefficient
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

theorem strict_width {r z : ℝ} (hr : r ≤ L.u) (hz : z ≤ L.v)
    {E : ℝ[X]} (hE : Width E) (hs : 5*L.c ≤ 2*L.H) :
    0 < L.residual true false (E * (X-C r) * (X-C z)) := by
  have hc : ∃ i ∈ Finset.range 5, 0 < E.coeff i := by
    by_contra! hd
    have hz₀ := hE.pos 1 one_pos
    rw [E.as_sum_range_C_mul_X_pow' (n := 5) (Nat.lt_succ_of_le hE.degree),
      Finset.sum_eq_zero (fun i hi => by
        rw [le_antisymm (hd i hi) (hE.coeff i),map_zero,zero_mul]),eval_zero] at hz₀
    exact lt_irrefl _ hz₀
  obtain ⟨i,hi,hi'⟩ := hc
  change 0 < L.testMap true false _
  rw [E.as_sum_range_C_mul_X_pow' (n := 5) (Nat.lt_succ_of_le hE.degree),
    Finset.sum_mul,Finset.sum_mul,map_sum]
  refine Finset.sum_pos' (fun j hj => ?_) ⟨i,hi,?_⟩
  · rw [mul_assoc,mul_assoc,← mul_assoc (X^j),C_mul',map_smul,smul_eq_mul]
    exact mul_nonneg (hE.coeff j)
      (L.single true false (fun _ => hs) hr hz ⟨j,Finset.mem_range.mp hj⟩)
  · rw [mul_assoc,mul_assoc,← mul_assoc (X^i),C_mul',map_smul,smul_eq_mul]
    let n : Fin 5 := ⟨i,Finset.mem_range.mp hi⟩
    exact mul_pos hi' ((L.strictBasis n hs).trans_le
      (L.single_bound true false (fun _ => hs) hr hz n))

end Window

end
end SPR.N9.Hermite66
