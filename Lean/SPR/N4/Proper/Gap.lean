import SPR.General.Success.Adjacent

/-!
# A reflected pair bounding the full quartic box
-/

namespace SPR.N4.Proper

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound
open scoped Topology

variable {K : RawBox 4} {a b : ℝ[X]}

/-- The upper even parabola lies strictly below zero at both extremes
of the odd root range. This includes a singleton odd range. -/
def top (K : RawBox 4) (t : ℝ) := K.upper 0 - K.lower 2 * t + K.upper 4 * t^2

private theorem negative (hs : K.Stable) {x y : ℝ}
    (hx : K.lower 1 ≤ x ∧ x ≤ K.upper 1) (hy : K.lower 3 ≤ y ∧ y ≤ K.upper 3) :
    top K (x / y) < 0 := by
  let v : Fin 5 → ℝ := ![K.upper 0,x,K.lower 2,y,K.upper 4]
  let p := polynomial (n := 4) v
  have hp : K.Contains p := by
    apply K.contains_polynomial
    intro i
    fin_cases i
    · exact ⟨K.ordered 0,le_rfl⟩
    · exact hx
    · exact ⟨le_rfl,K.ordered 2⟩
    · exact hy
    · exact ⟨K.ordered 4,le_rfl⟩
  have h₁ : 0 < x := (K.positive 1).trans_le hx.1
  have h₃ : 0 < y := (K.positive 3).trans_le hy.1
  have hc (i : Fin 5) : p.coeff i = v i := polynomial_coeff v i
  have he (t : ℝ) : (evenAxis p).eval t = top K t := by
    have hd : (evenAxis p).natDegree < 3 := Nat.lt_succ_of_le (evenAxis_degree_le hp.1.le)
    have a₀ : p.coeff 0 = K.upper 0 := hc 0
    have a₂ : p.coeff 2 = K.lower 2 := hc 2
    have a₄ : p.coeff 4 = K.upper 4 := hc 4
    rw [eval_eq_sum_range' hd]
    norm_num [top,Finset.sum_range_succ,coeff_evenAxis,a₀,a₂,a₄]
    ring
  have ho : oddAxis p = C x - C y * X := by
    apply Polynomial.funext
    intro t
    have hd : (oddAxis p).natDegree < 2 := Nat.lt_succ_of_le (oddAxis_degree_le hp.1.le)
    have a₁ : p.coeff 1 = x := hc 1
    have a₃ : p.coeff 3 = y := hc 3
    rw [eval_eq_sum_range' hd]
    norm_num [Finset.sum_range_succ,coeff_oddAxis,a₁,a₃]
    ring
  have hw := (RawBox.wronskians_raw hs (by decide) hp (div_pos h₁ h₃)).1
  have het : (oddAxis p).eval (x / y) = 0 := by
    rw [ho,eval_sub,eval_C,eval_mul,eval_C,eval_X,mul_div_cancel₀ _ h₃.ne',sub_self]
  have hed : (euler (oddAxis p)).eval (x / y) = -x := by
    rw [eval_euler,ho]
    simp
    field_simp
  rw [axisWronskian,eval_sub,eval_mul,he,hed,eval_mul,het,zero_mul,sub_zero] at hw
  exact neg_of_mul_pos_left hw (neg_nonpos.mpr h₁.le)

/-- Positive vertical gap below a parabola with the same coefficient of t. -/
structure Gap (K : RawBox 4) (u v : ℝ) : Prop where
  lower : K.upper 3 * u ≤ K.lower 1
  upper : K.upper 1 ≤ K.lower 3 * v
  sum : K.upper 4 * (u + v) = K.lower 2
  reserve : K.upper 0 < K.upper 4 * u * v

theorem gap (hs : K.Stable) : ∃ u v, Gap K u v := by
  let x := K.lower 1 / K.upper 3
  let y := K.upper 1 / K.lower 3
  let d := K.lower 2 / K.upper 4
  have hx : top K x < 0 := negative hs ⟨le_rfl,K.ordered 1⟩ ⟨K.ordered 3,le_rfl⟩
  have hy : top K y < 0 := negative hs ⟨K.ordered 1,le_rfl⟩ ⟨le_rfl,K.ordered 3⟩
  have h₄ := (K.positive 4).trans_le (K.ordered 4)
  have hd : K.upper 4 * d = K.lower 2 := mul_div_cancel₀ _ h₄.ne'
  let u := min x (d - y)
  refine ⟨u,d - u,?_,?_,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ((K.positive 3).trans_le (K.ordered 3))).mp (min_le_left ..)
  · rw [mul_comm]
    have hu : u ≤ d - y := min_le_right _ _
    apply (div_le_iff₀ (K.positive 3)).mp
    change y ≤ d - u
    linarith only [hu]
  · rw [show u + (d - u) = d by ring,hd]
  unfold top at hx hy
  rcases min_choice x (d - y) with he | he
  · rw [show u = x from he]
    linarith only [hx,congrArg (fun z ↦ z * x) hd]
  rw [show u = d - y from he]
  linarith only [hy,congrArg (fun z ↦ z * y) hd]

end
end SPR.N4.Proper
