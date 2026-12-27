import SPR.N9.Cross.Cone

/-!
# A mixed-radix certificate on a closed unit cube
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

open Set

def project : ℕ → Expr → Expr
  | 0, e => e
  | n+1, e => project n (changeAt n (.var n) (.add (.natCast 1) (.var n)) e).top

def Inside (n : ℕ) (e : Expr) :=
  ∀ x : ℕ → ℝ, (∀ j, 0 ≤ x j) → (∀ j < n, x j < 1) → 0 ≤ value x e

theorem interior {n : ℕ} {e : Expr} (h : Good (project n e)) : Inside n e := by
  induction n generalizing e with
  | zero => exact fun x hx _ => h x hx
  | succ n ih =>
    intro x hx hl
    let r := x n / (1 - x n)
    let y := Function.update x n r
    have hp := sub_pos.mpr (hl n (Nat.lt_succ_self _))
    have hr := div_nonneg (hx n) hp.le
    have he : y n = r := Function.update_self ..
    have hy (j : ℕ) (hj : j ≠ n) : y j = x j := Function.update_of_ne hj _ _
    have hn (j : ℕ) : 0 ≤ y j := by
      by_cases hj : j = n
      · rw [hj,he]
        exact hr
      rw [hy j hj]
      exact hx j
    have hb (j : ℕ) (hj : j < n) : y j < 1 := by
      rw [hy j hj.ne]
      exact hl _ (Nat.lt_succ_of_lt hj)
    rw [project] at h
    have hs := ih h y hn hb
    rw [change_spec n _ _ x y _ hy] at hs
    · apply nonneg_of_mul_nonneg_left hs
      apply pow_pos
      simp only [value,Nat.cast_one]
      exact add_pos_of_pos_of_nonneg one_pos (hn n)
    simp only [value,Nat.cast_one,he,r]
    field_simp
    ring

private theorem continuous (x : ℕ → ℝ) (e : Expr) :
    Continuous (fun t : ℝ => value (fun j => t*x j) e) := by
  induction e <;> simp only [value] <;> fun_prop

/-- All faces are included by scaling the whole argument toward zero. -/
theorem cube {n : ℕ} {e : Expr} (h : Good (project n e)) (x : ℕ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hb : ∀ j < n, x j ≤ 1) : 0 ≤ value x e := by
  have hs : closure (Ico (0:ℝ) 1) ⊆
      {t | 0 ≤ value (fun j => t*x j) e} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous x e))
    intro t ht
    exact interior h _ (fun j => mul_nonneg ht.1 (hx j))
      (fun j hj => (mul_le_of_le_one_right ht.1 (hb j hj)).trans_lt ht.2)
  rw [closure_Ico zero_ne_one] at hs
  simpa only [mem_setOf_eq,one_mul] using hs (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

end
end SPR.N9.Short66
