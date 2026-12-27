import SPR.N9.Adjacent.Power
import SPR.General.RadiusBound.AxisWronskian

/-!
# A sharp pointwise lower bound from one ordinary width jet

No degree cap is needed for the comparison. Positivity of coefficients
one and three suffices for strictness at every other positive argument.
-/
namespace SPR.N9.Adjacent
noncomputable section
open Polynomial SPR.General.RadiusBound Finset

variable {W : ℝ[X]} {x t : ℝ}

theorem cost_sum {ι : Type*} (u : Finset ι) (f g : ι → ℝ) (r : ℝ) (p : ℕ) :
    cost r (∑ i ∈ u, f i) (∑ i ∈ u, g i) p =
      ∑ i ∈ u, cost r (f i) (g i) p := by
  simp only [cost,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_sub,mul_add]

theorem width (hw : ∀ k, 0 ≤ W.coeff k)
    (h₁ : 0 < W.coeff 1) (h₃ : 0 < W.coeff 3)
    (hx : 0 < x) (ht : 0 < t) (hne : t ≠ x) (p : ℕ) :
    cost (t/x) (W.eval x) (x*W.derivative.eval x) p < W.eval t := by
  let n := W.natDegree + (euler W).natDegree + 4
  have hd : W.natDegree < n := by unfold n; omega
  have he : (euler W).natDegree < n := by unfold n; omega
  have hr := div_pos ht hx
  have hr' : t/x ≠ 1 := fun h => hne ((div_eq_one_iff_eq hx.ne').mp h)
  rw [← eval_euler,eval_eq_sum_range' hd,eval_eq_sum_range' he,eval_eq_sum_range' hd,cost_sum]
  have price (i : ℕ) : W.coeff i * t^i = W.coeff i * x^i * (t/x)^i := by
    rw [div_pow]
    field_simp
  have share (i : ℕ) : (euler W).coeff i * x^i = (i:ℝ)*(W.coeff i * x^i) := by
    rw [coeff_euler]
    ring
  apply Finset.sum_lt_sum
  · intro i _
    rw [price i,share]
    exact power hr.le (mul_nonneg (hw i) (pow_pos hx _).le) i p
  · have hk : ∃ i ∈ range n, 0 < W.coeff i ∧ (i < p ∨ p+1 < i) := by
      by_cases hp : 1 < p
      · exact ⟨1,mem_range.mpr (by unfold n; omega),h₁,Or.inl hp⟩
      exact ⟨3,mem_range.mpr (by unfold n; omega),h₃,Or.inr (by omega)⟩
    obtain ⟨i,hi,hc,hp⟩ := hk
    refine ⟨i,hi,?_⟩
    rw [price i,share]
    exact strict hr hr' (mul_pos hc (pow_pos hx _)) hp

end
end SPR.N9.Adjacent
