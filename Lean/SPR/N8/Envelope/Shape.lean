import SPR.N8.Intersection.Root

/-!
# The last comparison after the auxiliary distances have been isolated
-/

namespace SPR.N8.Envelope

noncomputable section

open Intersection

/-- Distances and the three chosen prices, with V normalized to one. -/
structure Shape where
  E : ℝ
  z : ℝ
  U : ℝ
  L : ℝ
  D : ℝ
  W : ℝ
  X : ℝ
  C : ℝ

namespace Shape

variable (A : Shape)

def ν := (1 - A.W + A.C) / A.E
def g := A.z * (A.X * (A.z + A.L) - 1) / (A.X * (A.z + A.L) + A.ν * A.L)
def R := (A.E - A.g) * (1 + A.ν * A.L) / (A.L + A.g)
def S := (A.E + A.L) * (1 - A.ν * A.g) / (A.L + A.g)
def lhs := A.R * A.L * (1 - A.g / A.U) / (A.D + A.g)
def rhs := A.S * A.g * (1 + A.L / A.U) / (A.L - A.D)
def last := A.C / A.D * (A.L + A.g)

/-- The necessary inequality at the auxiliary pole, with no free contact points. -/
def Feasible : Prop :=
  0 < A.g ∧ A.g < A.z ∧ 0 < A.R ∧ 0 < A.S ∧
    Real.sqrt A.rhs + Real.sqrt A.last < Real.sqrt A.lhs

/-- Multiply distances by t. The slope has inverse length units. -/
def stretch (t : ℝ) : Shape :=
  ⟨A.E * t, A.z * t, A.U * t, A.L * t, A.D * t, A.W, A.X / t, A.C⟩

variable {t : ℝ} (ht : 0 < t)

include ht

omit ht in
theorem scaleSlope : (A.stretch t).ν = A.ν / t := by
  dsimp only [stretch, ν]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem contract (a b : ℝ) : a / t * (b * t) = a * b := by
  field_simp

theorem scaleG : (A.stretch t).g = A.g * t := by
  rw [g, A.scaleSlope]
  dsimp only [stretch]
  rw [← add_mul, contract ht, contract ht]
  unfold g
  ring

theorem scaleR : (A.stretch t).R = A.R := by
  rw [R, A.scaleG ht, A.scaleSlope]
  dsimp only [stretch]
  rw [← sub_mul, ← add_mul, contract ht, mul_right_comm,
    mul_div_mul_right _ _ ht.ne']
  rfl

theorem scaleS : (A.stretch t).S = A.S := by
  rw [S, A.scaleG ht, A.scaleSlope]
  dsimp only [stretch]
  rw [← add_mul, ← add_mul, contract ht, mul_right_comm,
    mul_div_mul_right _ _ ht.ne']
  rfl

theorem scaleI : (A.stretch t).lhs = A.lhs := by
  rw [lhs, A.scaleR ht, A.scaleG ht]
  dsimp only [stretch]
  rw [mul_div_mul_right _ _ ht.ne', ← add_mul, ← mul_assoc, mul_right_comm _ t,
    mul_div_mul_right _ _ ht.ne']
  rfl

theorem scaleJ : (A.stretch t).rhs = A.rhs := by
  rw [rhs, A.scaleS ht, A.scaleG ht]
  dsimp only [stretch]
  rw [mul_div_mul_right _ _ ht.ne', ← sub_mul, ← mul_assoc, mul_right_comm _ t,
    mul_div_mul_right _ _ ht.ne']
  rfl

theorem scaleK : (A.stretch t).last = A.last := by
  dsimp only [last]
  rw [A.scaleG ht]
  dsimp only [stretch]
  rw [← add_mul, div_mul_eq_mul_div, ← mul_assoc, mul_div_mul_right _ _ ht.ne', div_mul_eq_mul_div]

theorem unscale (h : (A.stretch t).Feasible) : A.Feasible := by
  unfold Feasible at h
  rw [A.scaleG ht, A.scaleR ht, A.scaleS ht, A.scaleI ht, A.scaleJ ht, A.scaleK ht] at h
  exact ⟨pos_of_mul_pos_left h.1 ht.le, lt_of_mul_lt_mul_right h.2.1 ht.le, h.2.2⟩

end Shape

end
end SPR.N8.Envelope
