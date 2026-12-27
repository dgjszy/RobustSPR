import SPR.N9.FreeTable.Value

/-!
# Inverse parameters with positive projective denominators
-/

noncomputable section
namespace SPR.N9.FreeTable
open SPR.N8 Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open Panels (vec)

structure InRange (p : Page) (C a : ℝ) : Prop where
  dp : 0 < (p.den : ℝ)
  cp : 0 < (p.cap : ℝ)
  left : (p.lo : ℝ) ≤ p.den * C
  right : p.den * C < p.hi ∨ p.hi = 0 ∧ p.den = 1
  ap : 0 ≤ a
  top : p.cap * a < 1

variable {p : Page} {C a : ℝ}

theorem invert {x c : ℝ} (hp : 0 ≤ x) (hc : 0 < c) (hu : c * x < 1) :
    ∃ u : ℝ, 0 ≤ u ∧ u / (c * (1 + u)) = x := by
  have h := sub_pos.mpr hu
  refine ⟨c * x / (1 - c * x),div_nonneg (mul_nonneg hc.le hp) h.le,?_⟩
  have h₀ : 0 < 1 + c * x / (1 - c * x) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg hc.le hp) h.le)
  rw [div_eq_iff (mul_pos hc h₀).ne']
  field_simp
  ring

theorem invert_unit {x : ℝ} (hp : 0 ≤ x) (hu : x < 1) :
    ∃ u : ℝ, 0 ≤ u ∧ u / (1 + u) = x := by
  simpa only [one_mul] using invert hp one_pos (show (1:ℝ) * x < 1 by rwa [one_mul])

theorem InRange.distance (h : InRange p C a) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ b m o t,
      0 < value (vec r b m o t) p.distance.b ∧
      p.distance.pointAt (vec r b m o t) = vec C b m o t := by
  have hd := h.dp
  have hl := h.left
  have he := h.right
  by_cases e : p.hi = 0
  · have he' := (he.resolve_left (by rw [e];norm_num;exact le_trans (by positivity) hl)).2
    rw [he',Nat.cast_one,one_mul] at hl
    refine ⟨C - p.lo,sub_nonneg.mpr hl,?_⟩
    intro b m o t
    simp only [Page.distance,if_pos e,Change.pointAt]
    constructor
    · change 0 < ((1:ℕ):ℝ)
      norm_num
    · have h₀ : (p.lo:ℝ) + (C - p.lo) = C := by ring
      funext i
      rcases i with _|i
      · rw [Function.update_self]
        change ((p.lo : ℝ) + (C - p.lo)) / ((1:ℕ):ℝ) = C
        rw [h₀,Nat.cast_one,div_one]
      · rw [Function.update_of_ne (Nat.succ_ne_zero _)]
        rcases i with _|_|_|_|i <;> rfl
  have hh := sub_pos.mpr (he.resolve_right (fun g => e g.1))
  let r := (p.den * C - p.lo) / (p.hi - p.den * C)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hl) hh.le
  have hp : 0 < (p.den:ℝ) * (1 + r) := by positivity
  have hf : ((p.lo:ℝ) + p.hi * r) / (p.den * (1 + r)) = C := by
    rw [div_eq_iff hp.ne']
    unfold r
    field_simp
    ring
  refine ⟨r,hr,?_⟩
  intro b m o t
  simp only [Page.distance,if_neg e,Change.pointAt]
  constructor
  · change 0 < (p.den:ℝ) * (((1:ℕ):ℝ) + r)
    rwa [Nat.cast_one]
  · funext i
    rcases i with _|i
    · rw [Function.update_self]
      change ((p.lo:ℝ) + p.hi * r) / (p.den * (((1:ℕ):ℝ) + r)) = C
      rwa [Nat.cast_one]
    · rw [Function.update_of_ne (Nat.succ_ne_zero _)]
      rcases i with _|_|_|_|i <;> rfl


end SPR.N9.FreeTable
end
