import SPR.N9.Minor.Sum

/-!
# Finite mixtures of four readings and their cross products
-/

namespace SPR.N9.Minor

noncomputable section

open Finset

/-- Weighted sum of four readings, with no normalization of the weights. -/
def blend (n : ℕ) (w : ℕ → ℝ) (f : ℕ → Jet ℝ) : Jet ℝ :=
  ⟨∑ i ∈ range n, w i * (f i).a,∑ i ∈ range n, w i * (f i).b,
   ∑ i ∈ range n, w i * (f i).c,∑ i ∈ range n, w i * (f i).d⟩

def merge (u : ℝ) (v w : Jet ℝ) : Jet ℝ :=
  ⟨v.a + u * w.a,v.b + u * w.b,v.c + u * w.c,v.d + u * w.d⟩

theorem mixLeft (e : ℝ) (n : ℕ) (w : ℕ → ℝ) (f : ℕ → Jet ℝ) (v : Jet ℝ) :
    mix e (blend n w f) v = ∑ i ∈ range n, w i * mix e (f i) v := by
  simp only [mix,blend,sum_mul,mul_sum,← sum_sub_distrib,mul_sub]
  exact sum_congr rfl fun i _ ↦ by ring

theorem mixRight (e : ℝ) (n : ℕ) (w : ℕ → ℝ) (f : ℕ → Jet ℝ) (v : Jet ℝ) :
    mix e v (blend n w f) = ∑ i ∈ range n, w i * mix e v (f i) := by
  simp only [mix,blend,mul_sum,← sum_sub_distrib,mul_sub]
  exact sum_congr rfl fun i _ ↦ by ring

theorem mixBoth (e : ℝ) (w : ℕ → ℝ) (f g : ℕ → Jet ℝ) :
    mix e (blend 5 w f) (blend 5 w g) = quad w (fun i j ↦ mix e (f i) (g j)) := by
  rw [mixLeft]
  simp only [mixRight,mul_sum,quad,mul_assoc]

theorem mix_sum {e : ℝ} (f : ℕ → Jet ℝ) {w : ℕ → ℝ}
    (hn : ∀ i < 3, 0 ≤ w i)
    (h : ∀ s < 3, ∀ t < 3, 0 ≤ mix e (f s) (f t) + mix e (f t) (f s)) :
    0 ≤ mix e (blend 3 w f) (blend 3 w f) := by
  rw [mixLeft]
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  rw [two_mul]
  conv => rhs; lhs; simp only [mixRight,mul_sum]
  conv => rhs; rhs; simp only [mixRight,mul_sum]; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_nonneg fun i hi ↦ ?_
  rw [← sum_add_distrib]
  refine sum_nonneg fun j hj ↦ ?_
  have hu := mem_range.mp hi
  have hv := mem_range.mp hj
  rw [← mul_assoc,← mul_assoc,mul_comm (w j),← mul_add]
  exact mul_nonneg (mul_nonneg (hn _ hu) (hn _ hv)) (h i hu j hv)

end
end SPR.N9.Minor

