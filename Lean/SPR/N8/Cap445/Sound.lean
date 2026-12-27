import SPR.N8.Cap445.Charts

/-!
# Reading the packed coefficients over the real numbers
-/

namespace SPR.N8.Cap445

noncomputable section

namespace Chart

open Lean.Grind.CommRing SPR.N6.Tail.ExprValue

def vec (u v t : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => v
  | 2 => t
  | _ => 0

theorem eval (k : Chart) (a c e j : ℕ) (u v t : ℝ) :
    value (vec u v t) (k.formula a c e j) =
      k.gap (k.data (a : ℝ) u v) (c : ℝ) (e : ℝ)
        (j + ((j + 1 : ℕ) : ℝ)*t) (k.pieces*(1+t)) := by
  cases k <;> norm_num [formula, data, gap, value, vec, shifted]

theorem verified (k : Chart) {a c e j : ℕ} (h : k.test a c e = true)
    (hj : j < k.pieces) {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    0 ≤ k.gap (k.data (a : ℝ) u v) (c : ℝ) (e : ℝ)
      (j + ((j + 1 : ℕ) : ℝ)*t) (k.pieces*(1+t)) := by
  rw [← k.eval]
  apply Certificate.Radix.sound (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  rintro (_|_|_|i)
  · exact hu
  · exact hv
  · exact ht
  · exact le_rfl

/-- Only interior z is needed, including all internal subdivision points. -/
theorem stretch (k : Chart) {z : ℝ} (hz : 0 ≤ z) (h₁ : z < 1) :
    ∃ j : ℕ, j < k.pieces ∧ ∃ t : ℝ, 0 ≤ t ∧
      z * (k.pieces*(1+t)) = j + ((j + 1 : ℕ) : ℝ)*t := by
  have hp : 0 < (k.pieces : ℝ) := by cases k <;> norm_num [pieces, shifted]
  let j : ℕ := ⌊z * k.pieces⌋₊
  have h₂ : (j : ℝ) ≤ z * k.pieces := Nat.floor_le (by positivity)
  have h₃ : z * k.pieces < j + (1 : ℝ) := Nat.lt_floor_add_one _
  have h₄ : (j : ℝ) < k.pieces := h₂.trans_lt (mul_lt_of_lt_one_left hp h₁)
  have h₅ := sub_pos.mpr h₃
  refine ⟨j, by exact_mod_cast h₄, _, div_nonneg (sub_nonneg.mpr h₂) h₅.le, ?_⟩
  push_cast
  field_simp
  ring

end Chart

end
end SPR.N8.Cap445
