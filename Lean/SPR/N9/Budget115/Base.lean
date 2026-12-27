import SPR.N9.Initial115.Physical

/-!
# Positive ratios with a common additive cost
-/
namespace SPR.N9.Budget115
noncomputable section

open SPR.N8 Chord12
variable {a b : ℝ} {f g : ℝ → ℝ} {r s : ℝ}

/-- The implied multiplicative loss is at least 1+(b-a)r. -/
structure Bill (a b : ℝ) (f : ℝ → ℝ) (r : ℝ) : Prop where
  step : a < b
  amount : 0 ≤ r
  last : 0 < f b
  compare : (1+(b-a)*r)*f b ≤ f a

theorem Bill.first (h : Bill a b f r) : 0 < f a :=
  lt_of_lt_of_le (mul_pos (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sub_pos.mpr h.step).le h.amount)) h.last) h.compare

theorem Bill.mul (h : Bill a b f r) (k : Bill a b g s) :
    Bill a b (fun t => f t*g t) (r+s) := by
  refine ⟨h.step,add_nonneg h.amount k.amount,mul_pos h.last k.last,?_⟩
  have ht := sub_pos.mpr h.step
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.le k.amount)
  have hg := mul_le_mul h.compare k.compare (mul_pos hp k.last).le h.first.le
  have he := mul_nonneg (mul_nonneg (sq_nonneg (b-a)) (mul_nonneg h.amount k.amount))
    (mul_pos h.last k.last).le
  linarith only [hg,he]

/-- Both early and late factors have the same transfer formula. -/
def price (a b u v : ℝ) := (v-u)/((u-a)*(b-v))

theorem paid {u v : ℝ} (h₁ : u ≠ a) (h₂ : v ≠ b) (h₃ : u ≠ b) :
    (1+(b-a)*price a b u v)*ratio u v b = ratio u v a := by
  have := sub_ne_zero.mpr h₁
  have := sub_ne_zero.mpr h₁.symm
  have := sub_ne_zero.mpr h₂.symm
  have := sub_ne_zero.mpr h₃.symm
  unfold price ratio
  field_simp
  ring

end
end SPR.N9.Budget115
