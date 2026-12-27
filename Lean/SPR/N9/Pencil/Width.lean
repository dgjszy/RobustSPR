import SPR.N9.Pencil.Node

/-!
# Compare a quartic width at the last lower root and at the contact
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

theorem width_decreasing (W : ℝ[X]) (hd : W.natDegree ≤ 4)
    (hw : ∀ j, 0 ≤ W.coeff j) {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    W.eval t / t^4 ≤ W.eval s / s^4 := by
  rw [eval_eq_sum_range' (hd.trans_lt (by decide : 4 < 5)),
    eval_eq_sum_range' (hd.trans_lt (by decide : 4 < 5)),Finset.sum_div,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  have hk : j ≤ 4 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he (x : ℝ) (hx : 0 < x) : W.coeff j * x^j / x^4 = W.coeff j / x^(4-j) := by
    rw [div_eq_div_iff (pow_pos hx _).ne' (pow_pos hx _).ne',
      mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  rw [he t (hs.trans_le ht),he s hs]
  exact div_le_div_of_nonneg_left (hw j) (pow_pos hs _) (pow_le_pow_left₀ hs.le ht _)

theorem last_bound {ρ π γ δ s t μ : ℝ} (hm : 0 < μ)
    (hr : 0 ≤ ρ) (h₁ : ρ < π) (h₂ : π < γ) (h₃ : γ < δ) (h₄ : δ < s) (h₅ : s ≤ t) :
    μ * ((1-ρ/s)*(1-π/s)*(1-γ/s)*(1-δ/s)) ≤
      μ * ((1-ρ/t)*(1-π/t)*(1-γ/t)*(1-δ/s)) := by
  have hs := hr.trans_lt (h₁.trans (h₂.trans (h₃.trans h₄)))
  have h {u : ℝ} (hu : 0 ≤ u) : 1-u/s ≤ 1-u/t :=
    sub_le_sub_left (div_le_div_of_nonneg_left hu hs h₅) _
  have p {u : ℝ} (hu : u < s) : 0 ≤ 1-u/s :=
    (sub_pos.mpr ((div_lt_one hs).mpr hu)).le
  have r := p (h₁.trans (h₂.trans (h₃.trans h₄)))
  have v := p (h₂.trans (h₃.trans h₄))
  have hm₁ := mul_le_mul (h hr) (h (hr.trans h₁.le)) v (r.trans (h hr))
  have hm₂ := mul_le_mul hm₁ (h (hr.trans (h₁.trans h₂).le)) (p (h₃.trans h₄))
    ((mul_nonneg r v).trans hm₁)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm₂ (p h₄)) hm.le
end
end SPR.N9.Pencil

