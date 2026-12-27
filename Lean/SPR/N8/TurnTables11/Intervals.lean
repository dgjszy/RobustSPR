import SPR.N8.TurnTables11.Point

/-!
# Restoring the terminal interval and the two ranges of C
-/

namespace SPR.N8.TurnTables11

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


open RateTables12 BandTables12

theorem bounded {i a b : ℕ} {e : Expr} (x : ℕ → ℝ)
    (hb : 0 < (b : ℝ)) (hl : 0 ≤ x i) (hr : b * x i < (a : ℝ))
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ value (Function.update x i t) ((stretch i a b).clear e)) :
    0 ≤ value x e := by
  let t := b * x i / (a - b * x i)
  have hp := sub_pos.mpr hr
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hb.le hl) hp.le
  have hq : 0 < (b : ℝ) + b * t := by positivity
  have hz : (a : ℝ) * t / (b + b * t) = x i := by
    rw [div_eq_iff hq.ne']
    unfold t
    field_simp
    ring
  have hm := h t ht
  have h₁ : 0 < value (Function.update x i t) (stretch i a b).b := by
    simpa [value, stretch] using hq
  rw [Change.clear_spec _ h₁, Change.pointAt] at hm
  have h₂ := nonneg_of_mul_nonneg_left hm (pow_pos h₁ _)
  simpa [stretch, value, hz] using h₂

theorem unbounded {e : Expr} (x : ℕ → ℝ) (hl : 4 / 5 ≤ x 0)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ value (Function.update x 0 t) (ray.clear e)) :
    0 ≤ value x e := by
  let t := x 0 - 4 / 5
  have hm := h t (sub_nonneg.mpr hl)
  have h₁ : 0 < value (Function.update x 0 t) ray.b := by norm_num [value, ray]
  rw [Change.clear_spec _ h₁, Change.pointAt] at hm
  have h₂ := nonneg_of_mul_nonneg_left hm (pow_pos h₁ _)
  have hz : (4 + 5 * t) / 5 = x 0 := by unfold t; ring
  norm_num [ray, value, hz] at h₂
  exact h₂

theorem halves {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ a : Bool, (a.toNat : ℝ) ≤ 2 * u ∧ 2 * u ≤ (a.toNat : ℝ) + 1 := by
  rcases le_total (2 * u) 1 with h|h
  · exact ⟨false, by norm_num;linarith, by norm_num;linarith⟩
  · exact ⟨true, by norm_num;linarith, by norm_num;linarith⟩

end
end SPR.N8.TurnTables11
