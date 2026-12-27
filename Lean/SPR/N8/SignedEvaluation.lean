import SPR.N8.BandPosition

/-!
# Strict signs at the actual samples

The sign bit is true for a negative value. At every band boundary the
lifted phase is a specific integer multiple of a quarter turn. It determines
the sign of the other parity for every actual realization of this root.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- A strict real sign, with true denoting a negative evaluation. -/
def Signed (neg : Bool) (x : ℝ) : Prop := if neg then x < 0 else 0 < x

namespace Signed

variable {u v : Bool} {x y : ℝ}

theorem ne_zero (h : Signed u x) : x ≠ 0 := by
  cases u
  · exact ne_of_gt h
  · exact ne_of_lt h

theorem of_decide (hx : x ≠ 0) (h : decide (x < 0) = u) : Signed u x := by
  subst u
  rcases lt_or_gt_of_ne hx with hn | hp
  · simp [Signed, hn]
  · simp [Signed, hp.not_gt, hp]

theorem mul (hx : Signed u x) (hy : Signed v y) : Signed (u != v) (x * y) := by
  cases u <;> cases v
  · exact mul_pos hx hy
  · exact mul_neg_of_pos_of_neg hx hy
  · exact mul_neg_of_neg_of_pos hx hy
  · exact mul_pos_of_neg_of_neg hx hy

theorem pos_mul (hx : 0 < x) (hy : Signed v y) : Signed v (x * y) := by
  cases v
  · exact mul_pos hx hy
  · exact mul_neg_of_pos_of_neg hx hy

theorem opposite (hx : Signed u x) (h : x * y < 0) : Signed (!u) y := by
  cases u
  · exact (mul_neg_iff.mp h).resolve_right (fun ht ↦ ht.1.not_gt hx) |>.2
  · exact (mul_neg_iff.mp h).resolve_left (fun ht ↦ ht.1.not_gt hx) |>.2

theorem change (hx : Signed u x) (hy : Signed v y) (h : u ≠ v) : x * y < 0 := by
  have eq : (u != v) = true := by simp [h]
  have ht := hx.mul hy
  rw [eq] at ht
  exact ht

end Signed

private theorem quadrant_boundary_reading (j : Fin 7) :
    let θ := ((j : ℝ)+1) * (Real.pi/2)
    if j.val % 2 = 0 then Real.cos θ = 0 ∧ Signed (quadrantEvenNegative j) (Real.sin θ)
    else Real.sin θ = 0 ∧ Signed (quadrantEvenNegative j) (Real.cos θ) := by
  fin_cases j <;>
    norm_num [Signed, quadrantEvenNegative, show (2 : ℝ) * (Real.pi/2) = Real.pi by ring,
      show (3 : ℝ) * (Real.pi/2) = Real.pi/2 + Real.pi by ring,
      show (4 : ℝ) * (Real.pi/2) = Real.pi + Real.pi by ring,
      show (5 : ℝ) * (Real.pi/2) = Real.pi/2 + Real.pi + Real.pi by ring,
      show (6 : ℝ) * (Real.pi/2) = Real.pi + Real.pi + Real.pi by ring,
      show (7 : ℝ) * (Real.pi/2) = Real.pi/2 + Real.pi + Real.pi + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi]

variable {K : Box 8} (hs : K.Stable)

/-- A source root makes one physical axis vanish and fixes the strict
sign of the other, simultaneously for either choice of the other endpoint. -/
theorem bandPoint_values (j : Fin 7) (u v : Bool) :
    let x := bandPoint hs j u
    if j.val % 2 = 0 then
      (evenEnd K u).eval x = 0 ∧ Signed (quadrantEvenNegative j) ((oddEnd K v).eval x)
    else
      (oddEnd K u).eval x = 0 ∧ Signed (quadrantEvenNegative j) ((evenEnd K v).eval x) := by
  let x := bandPoint hs j u
  let a := parityCorner K (if j.val % 2 = 0 then u else v) (if j.val % 2 = 0 then v else u)
  have ha : K.Contains a := parityCorner_mem _ _ _
  have hx : 0 < x := bandPoint_pos hs j u
  have hw := Real.sqrt_pos.mpr hx
  have hc : sourcePhaseBands hs ha j = x := by
    dsimp only [a]
    rw [sourcePhaseBands_eq]
    split_ifs <;> rfl
  have haθ := sourcePhaseBands_phase hs ha j
  rw [hc] at haθ
  obtain ⟨he, ho⟩ := axis_values_of_phase hw (value_phase (hs a ha) ha.1 _)
  have hp := rootAmplitude_pos (hs a ha) (Real.sqrt x)
  rw [Real.sq_sqrt hx.le, haθ] at he ho
  dsimp only [a] at he ho hp
  rw [evenAxis_parityCorner] at he
  rw [oddAxis_parityCorner] at ho
  have ht := quadrant_boundary_reading j
  dsimp only at ht ⊢
  split_ifs at he ho hp ht ⊢ with hj
  · rw [he, ho, ht.1, mul_zero]
    exact ⟨rfl, Signed.pos_mul (div_pos hp hw) ht.2⟩
  · rw [ho, he, ht.1, mul_zero]
    exact ⟨rfl, Signed.pos_mul hp ht.2⟩

end
end SPR.N8
