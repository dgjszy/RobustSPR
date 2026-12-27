import SPR.N9.LowJet.Form

/-!
# Pull a cleared inequality back to any real coordinate system
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


theorem pull {x y : ℕ → ℝ} {i : ℕ} {a b e : Expr}
    (ht : 0 ≤ value y (subAt i a b e)) (hb : 0 < value y b)
    (ha : value y a = x i * value y b)
    (ho : ∀ j, j ≠ i → y j = x j) : 0 ≤ value x e := by
  rw [subAt,Split.change_spec _ _ _ _ _ ha ho] at ht
  exact nonneg_of_mul_nonneg_left ht (pow_pos hb _)

def pt (a b c d : ℝ) (e f : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => 0

def Unit (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1

theorem closed4 {e : Expr}
    (h : Radix.check 4 (turn 3 (turn 2 (turn 1 (turn 0 e)))) = true)
    {a b c d : ℝ} (ha : Unit a) (hb : Unit b) (hc : Unit c) (hd : Unit d) :
    0 ≤ value (pt a b c d 0 0) e := by
  have hm (i : ℕ) : Unit (pt a b c d 0 0 i) := by
    match i with
    | 0 => exact ha
    | 1 => exact hb
    | 2 => exact hc
    | 3 => exact hd
    | 4 | 5 | _ + 6 => exact ⟨le_rfl,zero_le_one⟩
  have he : On 0 e :=
    closer (closer (closer (closer (fun x hx _ => Radix.sound h x hx))))
  exact he _ (fun i => (hm i).1) (fun i _ => (hm i).2)

/-- Every point including both endpoints admits a closed interpolation parameter. -/
theorem segment {x l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    ∃ y, Unit y ∧ x = l * (1 - y) + u * y := by
  rcases (hl.trans hu).eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have hp := sub_pos.mpr h
  refine ⟨(x - l) / (u - l),⟨div_nonneg (sub_nonneg.mpr hl) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right hu l)⟩,?_⟩
  field_simp
  ring
end
end SPR.N9.LowJet
