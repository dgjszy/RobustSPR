import SPR.N8.RateTables12.Point

/-!
# Closed interval substitution in a coefficient test
-/

namespace SPR.N8.BandTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


def band (i a b : ℕ) : Change :=
  ⟨i, .num a + (.num (a + 1) : Expr) * .var i, .num b + (.num b : Expr) * .var i⟩

theorem continuous_update (e : Expr) (x : ℕ → ℝ) (i : ℕ) :
    Continuous (fun t => value (Function.update x i t) e) := by
  induction e with
  | var j =>
    by_cases h : j = i
    · subst j
      simp only [value, Function.update_self]
      exact continuous_id
    · simp only [value, Function.update_of_ne h]
      exact continuous_const
  | num _ | intCast _ | natCast _ => exact continuous_const
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k
  | pow _ n h => exact h.pow n
  | neg _ h => exact h.neg

/-- Restore a whole closed interval, including the endpoint not attained
by the rational map of the nonnegative ray. -/
theorem restore {i a b : ℕ} (hb : 0 < (b : ℝ)) {e : Expr} (x : ℕ → ℝ)
    (hl : (a : ℝ) ≤ b * x i) (hr : b * x i ≤ (a : ℝ) + 1)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ value (Function.update x i t) ((band i a b).clear e)) :
    0 ≤ value x e := by
  let f := fun y => value (Function.update x i y) e
  have lo := (div_le_iff₀ hb).mpr (_root_.mul_comm (b : ℝ) (x i) ▸ hl)
  have hi := (le_div_iff₀ hb).mpr (_root_.mul_comm (b : ℝ) (x i) ▸ hr)
  have hs : Set.Ioo ((a : ℝ) / b) (((a : ℝ) + 1) / b) ⊆ {y | 0 ≤ f y} := by
    intro y hy
    have hy₁ := (div_lt_iff₀ hb).mp hy.1
    have hy₂ := (lt_div_iff₀ hb).mp hy.2
    let t := (y * b - a) / (a + 1 - y * b)
    have hp := sub_pos.mpr hy₂
    have ht : 0 ≤ t := (div_pos (sub_pos.mpr hy₁) hp).le
    have hq : 0 < (b : ℝ) + b * t := by positivity
    have hz : ((a : ℝ) + (a + 1) * t) / (b + b * t) = y := by
      rw [div_eq_iff hq.ne']
      unfold t
      field_simp
      ring
    have hm := h t ht
    have h₁ : 0 < value (Function.update x i t) (band i a b).b := by
      simpa [value, band] using hq
    rw [Change.clear_spec _ h₁, Change.pointAt] at hm
    have h₂ := nonneg_of_mul_nonneg_left hm (pow_pos h₁ _)
    change 0 ≤ value (Function.update x i y) e
    simpa [band, value, hz] using h₂
  have hd := closure_minimal hs (isClosed_le continuous_const (continuous_update e x i))
  rw [closure_Ioo (div_lt_div_of_pos_right (lt_add_one (a : ℝ)) hb).ne] at hd
  have ht : 0 ≤ value (Function.update x i (x i)) e := hd ⟨lo, hi⟩
  simpa using ht

end
end SPR.N8.BandTables12
