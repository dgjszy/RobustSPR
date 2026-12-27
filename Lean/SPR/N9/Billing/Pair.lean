import SPR.N9.Billing.Match

/-!
# One supporting inequality for each of the two derivatives
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem tangent₀ (i : I) :
    S.B * (S.weight i * (S.σ i + S.τ i)) ≤
      S.weight i * (2 - 3 * S.q) +
      S.q ^ 3 * (S.weight i / ((1 - S.B * S.σ i) * (1 - S.B * S.τ i))) := by
  have h₁ := good S.Bp.le S.B1 ((S.σV i).trans S.V1).le
  have h₂ := good S.Bp.le S.B1 ((S.τV i).trans S.V1).le
  have h₃ := mul_le_mul_of_nonneg_left (tangent h₁ h₂ S.qp).1 (S.weight_pos i).le
  rw [show S.q ^ 3 * (S.weight i / ((1 - S.B * S.σ i) * (1 - S.B * S.τ i))) =
      S.weight i * (S.q ^ 3 / ((1 - S.B * S.σ i) * (1 - S.B * S.τ i))) by ring]
  linarith only [h₃]

theorem tangentB (i : I) :
    (3 / S.q - 2) * (S.weight i / ((1 - S.B * S.σ i) * (1 - S.B * S.τ i))) -
      S.weight i * (1 / S.q ^ 3) ≤
    S.B * (S.weight i / ((1 - S.B * S.σ i) * (1 - S.B * S.τ i)) *
      (hat S.B (S.σ i) + hat S.B (S.τ i))) := by
  have h₁ := good S.Bp.le S.B1 ((S.σV i).trans S.V1).le
  have h₂ := good S.Bp.le S.B1 ((S.τV i).trans S.V1).le
  have h₃ := mul_le_mul_of_nonneg_left (tangent h₁ h₂ S.qp).2 (S.weight_pos i).le
  convert h₃ using 1
  · ring
  rw [hat,hat]
  have aux {x : ℝ} (h : 0 < 1 - S.B * x) :
      S.B * (x / (1 - S.B * x)) = 1 / (1 - S.B * x) - 1 := by
    rw [← mul_div_assoc,eq_sub_iff_add_eq,div_add_one h.ne']
    congr 1
    ring
  rw [mul_left_comm, mul_add S.B, aux h₁, aux h₂]
  ring

theorem cheap :
    (∑ i, S.weight i * (S.σ i + S.τ i)) ≤ (1 - S.m) * (2 * S.y) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ S.tangent₀ i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,S.unit] at he
  change _ ≤ _ + S.q ^ 3 * S.high S.B at he
  apply le_of_mul_le_mul_left _ S.Bp
  linarith only [he,congrArg (fun x ↦ S.q * x) S.qeq,
    congrArg (fun x ↦ (1 - S.m) * x) S.yq]

theorem dear : S.high S.B * (2 * hat S.B S.y) ≤ S.rate S.B := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ S.tangentB i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,S.unit,← Finset.mul_sum] at he
  change (3 / S.q - 2) * S.high S.B - (1 - S.m) * (1 / S.q ^ 3) ≤ S.B * S.rate S.B at he
  apply le_of_mul_le_mul_left _ S.Bp
  apply le_trans _ he
  rw [← S.qeq,hat,S.yq]
  have hq := S.qp
  have eq := S.yq
  generalize S.q = d, S.B = b at hq eq ⊢
  field_simp
  exact le_of_eq (by linear_combination -2 * S.high b * eq)

end Site

end
end SPR.N9.Billing

