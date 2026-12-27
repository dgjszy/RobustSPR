import SPR.N9.RatioCost.Cap

/-!
# One interpolation defect for both actual evaluations
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Cap
variable (P : Cap) {α i x y z u : ℝ}

def defect (α i : ℝ) := (1 - α) * (1 - i) / ((1 - P.b) * (1 - P.p))

theorem mass : P.defect α i * (1 - P.b) * (1 - P.p) = (1 - α) * (1 - i) := by
  rw [defect,mul_assoc,div_mul_cancel₀ _ (mul_pos P.k P.l).ne']

theorem left (h : y * (1 - P.b) = -(P.b - α) * (P.b - i)) :
    y = P.b + 1 - α - i - (1 - P.p) * P.defect α i := by
  apply mul_right_cancel₀ P.k.ne'
  linarith only [h,P.mass (α := α) (i := i)]

theorem diff (h : y * (1 - P.b) = -(P.b - α) * (P.b - i))
    (g : z * (1 - P.p) = -(P.p - α) * (P.p - i)) :
    z - y = (P.p - P.b) * (1 - P.defect α i) := by
  rw [P.left h]
  apply mul_right_cancel₀ P.l.ne'
  linarith only [g,P.mass (α := α) (i := i)]

/-- No sign assumption on the affine coordinate α is required. -/
theorem both (ha : α < 1) (hi : i < 1) (hu : 1 < u)
    (h : Below P.X P.Y x y z) (hy : y * (1 - P.b) = -(P.b - α) * (P.b - i))
    (hz : z * (1 - P.p) = -(P.p - α) * (P.p - i)) :
    α * i + x ≤ P.m ∧ (u - P.b + P.e) * (u - 1) < (u - α) * (u - i) := by
  have hr : 0 < P.defect α i :=
    div_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hi)) (mul_pos P.k P.l)
  have he := P.diff hy hz
  have hl := P.left hy
  constructor
  · have hh := P.ceiling h he
    linarith only [hh,hl,P.mass (α := α) (i := i),mul_le_mul_of_nonneg_right P.mp hr.le]
  have hu' := sub_pos.mpr hu
  have ht := mul_lt_mul_of_pos_right (mul_pos P.k P.l) hr
  have hh := mul_le_mul_of_nonneg_right (P.floor h he) hu'.le
  have hm := mul_le_mul_of_nonneg_right P.el (mul_pos hr hu').le
  linarith only [ht,hh,hm,P.mass (α := α) (i := i),hl,congrArg (fun r => r * u) hl]

end Cap

end
end SPR.N9.RatioCost
