import SPR.N9.RatioCost.Linear

/-!
# The empty interpolation endpoint bounds both costs
-/
namespace SPR.N9.RatioCost
noncomputable section

/-- X and Y are the upper model at b and p. Only an empty comparison and X > 0
are needed to prove that the secant is positive. -/
structure Cap where
  b : ℝ
  p : ℝ
  X : ℝ
  Y : ℝ
  bp : 0 < b
  lt : b < p
  p1 : p < 1
  xp : 0 < X
  empty : Below X Y 1 (1 / (1 - b)) (1 / (1 - p))

namespace Cap
variable (P : Cap)
def e := P.X * (P.p - P.b) / (P.Y - P.X)
def m := P.b - (P.X - 1) * (P.p - P.b) / (P.Y - P.X)
theorem dp : 0 < P.p - P.b := sub_pos.mpr P.lt
theorem l : 0 < 1 - P.p := sub_pos.mpr P.p1
theorem k : 0 < 1 - P.b := sub_pos.mpr (P.lt.trans P.p1)
theorem comp : P.X * (P.p - P.b) ≤ (1 - P.p) * (P.Y - P.X) := by
  have h := P.empty.level
  have h₁ := P.k
  have h₂ := P.l
  field_simp at h
  linarith only [h]
theorem inc : 0 < P.Y - P.X :=
  pos_of_mul_pos_right ((mul_pos P.xp P.dp).trans_le P.comp) P.l.le
theorem ep : 0 < P.e := div_pos (mul_pos P.xp P.dp) P.inc
theorem el : P.e ≤ 1 - P.p := (div_le_iff₀ P.inc).mpr P.comp
theorem mp : P.b * P.p ≤ P.m := by
  have h := P.empty.slope
  have h₁ := P.k
  have h₂ := P.l
  rw [m,le_sub_comm,div_le_iff₀ P.inc]
  field_simp at h
  linarith only [h]
theorem pos : 0 < P.m := (mul_pos P.bp (P.bp.trans P.lt)).trans_le P.mp

variable {x y z : ℝ}
theorem floor (h : Below P.X P.Y x y z) {r : ℝ}
    (he : z - y = (P.p - P.b) * (1 - r)) :
    P.e * (1 - r) ≤ y := by
  rw [e,div_mul_eq_mul_div,div_le_iff₀ P.inc,mul_assoc,← he]
  linarith only [h.level]

theorem ceiling (h : Below P.X P.Y x y z) {r : ℝ}
    (he : z - y = (P.p - P.b) * (1 - r)) :
    (P.b - P.m) * (1 - r) ≤ y - x := by
  rw [m,sub_sub_cancel,div_mul_eq_mul_div,div_le_iff₀ P.inc,mul_assoc,← he]
  linarith only [h.slope]

end Cap

end
end SPR.N9.RatioCost
