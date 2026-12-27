import SPR.N9.Separated.Transport

/-!
# Three frequency zones for the seven separators

The small scale is s². Positive renormalizations of the two axes remove
the diverging powers at the bridge and at the high cuts.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

open General.Split

def bridge (p : Fin 2) (v : Vec) (s : ℝ) :=
  if p = 0 then v 0 * s^2 - v 2 * s + v 4 - v 6 * s + v 8 * s^2
  else v 1 * s^2 - v 3 * s + v 5 - v 7 * s + v 9 * s^2

def upper (p : Fin 2) (v : Vec) (s t : ℝ) :=
  if p = 0 then v 0 * s^4 - v 2 * s^2 * t + v 4 * t^2 - v 6 * t^3 + v 8 * t^4
  else v 1 * s^4 - v 3 * s^2 * t + v 5 * t^2 - v 7 * t^3 + v 9 * t^4

theorem bridge_eq (p : Fin 2) (v : Vec) {s : ℝ} (hs : 0 < s) :
    s^2 * component p (shrink (s^2) v) (1 / s) = bridge p v s := by
  unfold bridge component
  split <;> simp only [E, O, scale, shrink, Matrix.cons_val] <;>
    field_simp

theorem upper_eq (p : Fin 2) (v : Vec) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    s^4 * component p (shrink (s^2) v) (t / s^2) = upper p v s t := by
  unfold upper component
  split <;> simp only [E, O, scale, shrink, Matrix.cons_val] <;>
    field_simp

private theorem left_eq (p : Fin 2) (v : Vec) (t : ℝ) :
    component p (shrink (0^2) v) t = reads p (left v) t := by
  have h₁ : reads 0 (left v) t = v 0 - v 2 * t + v 4 * t^2 := (left_axes v t).1
  have h₂ : reads 1 (left v) t = v 1 - v 3 * t + v 5 * t^2 := (left_axes v t).2
  fin_cases p
  · change E (shrink (0^2) v) t = reads 0 (left v) t
    rw [h₁]
    change 1 * v 0 - 1 * v 2 * t + 1 * v 4 * t^2 - 0^2 * v 6 * t^3 + (0^2)^2 * v 8 * t^4 = _
    ring
  · change O (shrink (0^2) v) t = reads 1 (left v) t
    rw [h₂]
    change 1 * v 1 - 1 * v 3 * t + 1 * v 5 * t^2 - 0^2 * v 7 * t^3 + (0^2)^2 * v 9 * t^4 = _
    ring

private theorem right_eq (p : Fin 2) (v : Vec) (t : ℝ) :
    upper p v 0 t = t^2 * reads p (right v) t := by
  fin_cases p
  · change v 0 * 0^4 - v 2 * 0^2 * t + v 4 * t^2 - v 6 * t^3 + v 8 * t^4 =
      t^2 * (evenAxis (polynomial (right v))).eval t
    rw [(right_axes v _).1]
    ring
  · change v 1 * 0^4 - v 3 * 0^2 * t + v 5 * t^2 - v 7 * t^3 + v 9 * t^4 =
      t^2 * (oddAxis (polynomial (right v))).eval t
    rw [(right_axes v _).2]
    ring

theorem lower_cuts {x : Triple} (h : Cuts (low K) x) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i : Fin 3, ∀ p : Fin 2, ∀ v ∈ Icc K.lower K.upper,
      0 < sign p.val i.val * component p (shrink (s^2) v) (x i) := by
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun p ↦ tube_sign ?_ ?_
  · unfold component
    split <;> simp only [E,O,shrink,scale,Matrix.cons_val] <;> fun_prop
  intro v hv
  rw [left_eq]
  exact h.side i p _ (mem_low hv)

theorem middle_cut (K : RawBox 9) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ p : Fin 2, ∀ v ∈ Icc K.lower K.upper, 0 < bridge p v s := by
  refine eventually_all.mpr fun p ↦ tube_sign ?_ ?_
  · unfold bridge
    split <;> fun_prop
  intro v hv
  fin_cases p
  · simpa [bridge] using (K.positive 4).trans_le (hv.1 4)
  · simpa [bridge] using (K.positive 5).trans_le (hv.1 5)

theorem upper_cuts {y : Triple} (h : Cuts (high K) y) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i : Fin 3, ∀ p : Fin 2, ∀ v ∈ Icc K.lower K.upper,
      0 < sign p.val i.val * upper p v s (y i) := by
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun p ↦ tube_sign ?_ ?_
  · unfold upper
    split <;> fun_prop
  intro v hv
  rw [right_eq, mul_left_comm]
  exact mul_pos (sq_pos_of_pos (h.pos _)) (h.side i p _ (mem_high hv))

end
end SPR.N9.Separated
