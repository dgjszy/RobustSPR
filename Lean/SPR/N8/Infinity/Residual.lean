import SPR.N8.Infinity.Physical

/-!
# Homogeneous transform of the low residuals

Use the two physical roots i and v as a basis for linear forms.
A nonnegative cubic, even if its degree drops, transforms to a cubic
with a real linear factor between the transformed zero and infinity.
No choice of a complex root is needed.
-/

namespace SPR.N8.Infinity

open Polynomial Filter Set

noncomputable section

/-- Homogeneous evaluation at a point represented by (x,y) with respect to v,i. -/
def lift3 (P : ℝ[X]) (v i x y : ℝ) :=
  P.coeff 0 * (x + y) ^ 3 + P.coeff 1 * (v * x + i * y) * (x + y) ^ 2 +
    P.coeff 2 * (v * x + i * y) ^ 2 * (x + y) + P.coeff 3 * (v * x + i * y) ^ 3

variable {P : ℝ[X]} {i v : ℝ}

theorem eval3 (hd : P.natDegree ≤ 3) (z : ℝ) :
    P.eval z = P.coeff 0 + P.coeff 1 * z + P.coeff 2 * z ^ 2 + P.coeff 3 * z ^ 3 := by
  rw [eval_eq_sum_range' (show P.natDegree < 4 by omega)]
  simp [Finset.sum_range_succ]

theorem lift3_eval (hd : P.natDegree ≤ 3) (v i x y : ℝ) (he : x + y ≠ 0) :
    lift3 P v i x y = (x + y) ^ 3 * P.eval ((v * x + i * y) / (x + y)) := by
  rw [eval3 hd,lift3]
  field_simp

theorem top_nonneg {n : ℕ} (hd : P.natDegree ≤ n)
    (hp : ∀ z : ℝ, 0 ≤ z → 0 ≤ P.eval z) : 0 ≤ P.coeff n := by
  rcases hd.eq_or_lt with he | hl
  · subst n
    by_cases h : P.natDegree = 0
    · rw [h,coeff_zero_eq_eval_zero]
      exact hp 0 le_rfl
    by_contra! hc
    have ht := P.tendsto_atBot_of_leadingCoeff_nonpos
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)) hc.le
    obtain ⟨z,hz,hv⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (ht.eventually (eventually_lt_atBot (0 : ℝ)))).exists
    exact (hp z hz.le).not_gt hv
  · rw [coeff_eq_zero_of_natDegree_lt hl]

/-- The sign change between infinity and zero can include an endpoint. -/
theorem lift3_root (hi : 0 < i) (hiv : i < v) (hd : P.natDegree ≤ 3)
    (hp : ∀ z : ℝ, 0 ≤ z → 0 ≤ P.eval z) :
    ∃ c ∈ Icc (i / v) 1, lift3 P v i (-c) 1 = 0 := by
  have hv := hi.trans hiv
  have ho := (div_lt_one hv).mpr hiv
  have h₁ : lift3 P v i (-1) 1 ≤ 0 := by
    simp only [lift3,neg_add_cancel,zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,mul_neg,mul_one]
    apply mul_nonpos_of_nonneg_of_nonpos (top_nonneg hd hp)
    exact Odd.pow_nonpos (by decide : Odd 3) (by linarith)
  have h₂ : 0 ≤ lift3 P v i (-(i/v)) 1 := by
    have he : 0 < -(i/v)+1 := by linarith
    rw [lift3_eval hd _ _ _ _ he.ne', show v * -(i/v)+i*1 = 0 by field_simp; ring,zero_div]
    exact mul_nonneg (pow_nonneg he.le _) (hp 0 le_rfl)
  have hc : Continuous (fun c ↦ lift3 P v i (-c) 1) := by unfold lift3; fun_prop
  exact intermediate_value_Icc' ho.le hc.continuousOn ⟨h₁,h₂⟩

/-- Factorization with an explicit leading scale and unrestricted quadratic. -/
theorem lift3_factor (hi : 0 < i) (hiv : i < v) (hd : P.natDegree ≤ 3)
    (hp : ∀ z : ℝ, 0 ≤ z → 0 ≤ P.eval z) (hv : 0 < P.eval v) :
    ∃ c ∈ Icc (i / v) 1, ∃ n N : ℝ, ∀ x y : ℝ,
      lift3 P v i x y = P.eval v * (x + c * y) * (x ^ 2 + 2 * n * x * y + N * y ^ 2) := by
  obtain ⟨c,hc,hz⟩ := lift3_root hi hiv hd hp
  let a := 3*P.coeff 0 + P.coeff 1*(2*v+i) + P.coeff 2*(v^2+2*v*i) +
    3*P.coeff 3*v^2*i
  let b := 3*P.coeff 0 + P.coeff 1*(v+2*i) + P.coeff 2*(i^2+2*v*i) +
    3*P.coeff 3*v*i^2
  let n := (a-P.eval v*c)/(2*P.eval v)
  let N := (b-2*P.eval v*c*n)/P.eval v
  have h₁ : 2*P.eval v*n = a-P.eval v*c := mul_div_cancel₀ _ (by positivity)
  have h₂ : P.eval v*N = b-2*P.eval v*c*n := mul_div_cancel₀ _ hv.ne'
  refine ⟨c,hc,n,N,fun x y ↦ ?_⟩
  have he : lift3 P v i x y =
      P.eval v*x^3 + a*x^2*y + b*x*y^2 +
      (lift3 P v i (-c) 1 + P.eval v*c^3 - a*c^2 + b*c)*y^3 := by
    rw [eval3 hd]
    dsimp only [a,b,lift3]
    ring
  rw [he,hz]
  linear_combination -(x^2*y-c^2*y^3)*h₁ - (x*y^2+c*y^3)*h₂

end
end SPR.N8.Infinity
