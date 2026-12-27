import SPR.N9.Middle.Cube

/-!
# Three charts, including the common seams
-/
namespace SPR.N9.Middle
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet
variable {x b u m r v : ℝ}

def Pass (x b u m r n d : ℝ) := ∀ e l : Bool, ∃ a c, 0 < a ∧ 0 ≤ c ∧
  0 ≤ total e l x b u m r n d a c

set_option maxHeartbeats 2000000 in
-- Evaluate the full price and angle expression for all four endpoint choices.
theorem cell0 (H : Cube x b v (2 * m) r)
    (hv : (3 - 4 * m) * v = u) : Pass x b u m r 2 1 := by
  intro e l
  obtain ⟨a,c,ha,hc,hh⟩ := H.apply (k := 0) (by decide) e l
  refine ⟨a,c,ha,hc,?_⟩
  simp only [chart] at hh
  have ht : 0 ≤ value (Fold.args x b v m r a c 0)
      (subAt 2 ((N 3 - N 4 * .var 3) * .var 2) (N 1) (basic 0 e l)) := by
    refine pull hh ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,Fold.args]
      ring
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  have hf : 0 ≤ value (Fold.args x b u m r a c 0) (basic 0 e l) := by
    refine pull ht ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,Fold.args]
      exact hv
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  cases e <;> cases l <;> simpa only [basic,total,price,angle,base,subtract,quotient,
    den,g₀,g₁,value,Fold.args,N,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    Bool.false_eq_true, Nat.succ_ne_zero, ↓reduceIte] using! hf

set_option maxHeartbeats 2000000 in
-- Evaluate the full price and angle expression for all four endpoint choices.
theorem cell1 (H : Cube x b u (4 * m - 2) r)
    : Pass x b u m r 1 m := by
  intro e l
  obtain ⟨a,c,ha,hc,hh⟩ := H.apply (k := 1) (by decide) e l
  refine ⟨a,c,ha,hc,?_⟩
  simp only [chart] at hh
  have ht : 0 ≤ value (Fold.args x b u m r a c 0)
      (basic 1 e l) := by
    refine pull hh ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,Fold.args]
      ring
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  cases e <;> cases l <;> simpa only [basic,total,price,angle,base,subtract,quotient,
    den,g₀,g₁,value,Fold.args,N,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    Bool.false_eq_true, Nat.succ_ne_zero, ↓reduceIte] using! ht

set_option maxHeartbeats 2000000 in
-- Evaluate the full price and angle expression for all four endpoint choices.
theorem cell2 (H : Cube x v u (4 * m - 3) r)
    (hv : (5 - 4 * m) * v = b * 2) : Pass x b u m r 1 m := by
  intro e l
  obtain ⟨a,c,ha,hc,hh⟩ := H.apply (k := 2) (by decide) e l
  refine ⟨a,c,ha,hc,?_⟩
  simp only [chart] at hh
  have ht : 0 ≤ value (Fold.args x v u m r a c 0)
      (subAt 1 ((N 5 - N 4 * .var 3) * .var 1) (N 2) (basic 2 e l)) := by
    refine pull hh ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,Fold.args]
      ring
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  have hf : 0 ≤ value (Fold.args x b u m r a c 0) (basic 2 e l) := by
    refine pull ht ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,Fold.args]
      exact hv
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  cases e <;> cases l <;> simpa only [basic,total,price,angle,base,subtract,quotient,
    den,g₀,g₁,value,Fold.args,N,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    Bool.false_eq_true, Nat.succ_ne_zero, ↓reduceIte] using! hf
end
end SPR.N9.Middle
