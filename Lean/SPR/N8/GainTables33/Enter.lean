import SPR.N8.GainTables33.Interpret

/-!
# Entering a region by the two explicit inverse substitutions
-/

namespace SPR.N8.GainTables33

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


namespace Panel

open Panels (vec)

theorem enter (p : Panel) {z D r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (hz : 0 < z)
    (a : match p with
    | C => (1 + 3 * r) / (3 + 3 * r) = z
    | Panel.D => (1 + 2 * r) / (3 + 3 * r) = z
    | _ => r / (3 + 3 * r) = z)
    (b : match p with
    | A => z * d / (1 + d) = D
    | B => (z * (2 + z) + d) / ((2 + z) * (1 + d)) = D
    | C => d / ((2 + z) * (1 + d)) = D
    | _ => (1 + (2 + z) * d) / (2 + z) = D) :
    p.InChart z D := by
  refine ⟨r, d, hr, hd, ?_⟩
  intro t u w
  have ha (e f : Expr) (x : ℕ → ℝ) : value x (e + f) = value x e + value x f := rfl
  have hm (e f : Expr) (x : ℕ → ℝ) : value x (e * f) = value x e * value x f := rfl
  refine ⟨?_, Panels.Panel.setZ (by cases p <;> rfl) _ _ _ _ _ _ ?_, ?_,
    Panels.Panel.setD (by cases p <;> rfl) _ _ _ _ _ _ ?_⟩
  all_goals
    cases p <;> simp only [coord, depth, ha, hm, Nat.cast_one, Nat.cast_ofNat,
      value, vec] at a b ⊢
  all_goals first | assumption | positivity

variable {z D : ℝ}

theorem left (hz : 0 < z) (hu : z < 1 / 3) :
    ∃ r : ℝ, 0 ≤ r ∧ r / (3 + 3 * r) = z := by
  have h : 0 < 1 - 3 * z := by linarith
  refine ⟨3 * z / (1 - 3 * z), by positivity, ?_⟩
  field_simp
  ring

theorem higher (hz : 0 < z) (hd : 1 ≤ (2 + z) * D) :
    ∃ d : ℝ, 0 ≤ d ∧ (1 + (2 + z) * d) / (2 + z) = D := by
  have hp : 0 < 2 + z := by positivity
  refine ⟨((2 + z) * D - 1) / (2 + z), div_nonneg (sub_nonneg.mpr hd) hp.le, ?_⟩
  field_simp
  ring

theorem a (hz : 0 < z) (hu : z < 1 / 3) (hd : 0 < D) (he : D < z) :
    A.InChart z D := by
  obtain ⟨r, hr, er⟩ := left hz hu
  have h := sub_pos.mpr he
  apply enter A hr (div_pos hd h).le hz er
  change z * (D / (z - D)) / (1 + D / (z - D)) = D
  field_simp
  ring

theorem b (hz : 0 < z) (hu : z < 1 / 3) (hd : z ≤ D) (he : (2 + z) * D < 1) :
    B.InChart z D := by
  obtain ⟨r, hr, er⟩ := left hz hu
  have h := sub_pos.mpr he
  have hh := sub_nonneg.mpr hd
  have h₁ := div_nonneg (mul_nonneg (by positivity : 0 ≤ 2 + z) hh) h.le
  apply enter B hr h₁ hz er
  dsimp only
  rw [div_eq_iff (by positivity : 0 < (2 + z) * (1 + (2 + z) * (D - z) / (1 - (2 + z) * D))).ne']
  field_simp
  ring

end Panel

end
end SPR.N8.GainTables33
