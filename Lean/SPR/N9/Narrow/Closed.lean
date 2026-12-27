import SPR.N9.Narrow.Form

/-!
# Closing each face of the unit cube without testing its vertices
-/

namespace SPR.N9.Narrow

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone SplitGain.Cap

namespace Price

open Set

private theorem smooth (x : ℕ → ℝ) (i : ℕ) (e : Expr) :
    Continuous fun t => value (Function.update x i t) e := by
  induction e with
  | var j =>
    by_cases hj : j = i
    · subst j
      simp only [value,Function.update_self]
      exact continuous_id
    simp only [value,Function.update_of_ne hj]
    exact continuous_const
  | num _ | natCast _ | intCast _ => exact continuous_const
  | add _ _ f g => exact f.add g
  | sub _ _ f g => exact f.sub g
  | mul _ _ f g => exact f.mul g
  | neg _ f => exact f.neg
  | pow _ n f => exact f.pow n

/-- All coordinates from position i onward already lie in the closed unit interval. -/
def On (i : ℕ) (e : Expr) := ∀ x : ℕ → ℝ, (∀ j, 0 ≤ x j) →
  (∀ j, i ≤ j → x j ≤ 1) → 0 ≤ value x e

theorem closer {i : ℕ} {e : Expr} (h : On (i + 1) (turn i e)) : On i e := by
  intro x hn hu
  have hor : x i ∈ closure (Ico (0:ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨hn i,hu i le_rfl⟩
  have hc : IsClosed {t | 0 ≤ value (Function.update x i t) e} :=
    isClosed_le continuous_const (smooth x i e)
  suffices x i ∈ {t | 0 ≤ value (Function.update x i t) e} by simpa using this
  apply closure_minimal _ hc hor
  rintro t ⟨ht,ht'⟩
  let y := Function.update x i (t / (1 - t))
  let z := Function.update x i t
  have hp := sub_pos.mpr ht'
  have hy : ∀ j, 0 ≤ y j := by
    intro j
    by_cases hj : j = i
    · simpa [y,hj] using div_nonneg ht hp.le
    simpa [y,hj] using hn j
  have hh := h y hy (by
    intro j hj
    have hj' : j ≠ i := by omega
    simpa [y,hj'] using hu j (by omega))
  let a : Expr := .var i
  let b : Expr := N 1 + .var i
  have he : value y a = z i * value y b := by
    simp [a,b,z,y,value,N]
    field_simp
    ring
  have hb : 0 < value y b := by
    simpa [b,value,N] using add_pos_of_pos_of_nonneg one_pos (hy i)
  have ho (j : ℕ) (hj : j ≠ i) : y j = z j := by simp [y,z,hj]
  unfold turn at hh
  rw [Cross.Split.change_spec i a b z y he ho e] at hh
  exact nonneg_of_mul_nonneg_left hh (pow_pos hb _)

theorem cube_sound {d : ℕ} {e : Expr} (h : Radix.check 6 (cube d e) = true) :
    On 0 e := by
  apply closer
  apply closer
  apply closer
  apply closer
  apply closer
  apply closer
  intro x hx _
  have he := Radix.sound h x hx
  have hp : 0 < value x (N 1 + .var 5) := by
    simpa [value,N] using add_pos_of_pos_of_nonneg one_pos (hx 5)
  exact nonneg_of_mul_nonneg_left he (pow_pos hp d)

end Price

end
end SPR.N9.Narrow

