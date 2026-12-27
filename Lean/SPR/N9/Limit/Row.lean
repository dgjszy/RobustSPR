import SPR.N9.Limit.Order

/-!
# The divided and ordinary contact rows have common alternating heights
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

/-- The two unscaled row entries. Lower rows use the spectrum after division by t. -/
def entryF (i : Fin 10) : ℝ :=
  if u.ec i then (u.A false true).eval (u.t i) else u.G.eval (u.t i)

def entryH (i : Fin 10) : ℝ :=
  if u.ec i then u.t i * u.H₀ i else u.H₀ i

def height (i : Fin 10) : ℝ := u.entryH i / u.X₀ i

theorem row_zero (i : Fin 10) : u.entryF i * u.X₀ i + u.entryH i * u.C₀ i = 0 := by
  cases he : u.ec i
  · have h := u.lower_tight (i := i) he
    rw [lower,eval_add,eval_mul,eval_mul] at h
    rw [entryF,entryH,he,if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,
      mul_comm,mul_comm (u.H₀ i)]
    exact h
  have h := u.tight i
  change (u.S (u.ec i) (u.oc i)).eval (u.t i) = 0 at h
  rw [S,spectrum,he,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at h
  rw [entryF,entryH,he,if_pos rfl,if_pos rfl,mul_comm,mul_assoc,
    mul_comm (u.H₀ i),← mul_assoc]
  exact h

theorem row_H (i : Fin 10) : u.entryH i = u.height i * u.X₀ i :=
  (div_mul_cancel₀ _ (u.X_ne i)).symm

theorem row_F (i : Fin 10) : u.entryF i = -u.height i * u.C₀ i := by
  have hh := u.row_zero i
  rw [u.row_H] at hh
  apply mul_right_cancel₀ (u.X_ne i)
  linarith only [hh]

theorem height_sign (i : Fin 10) : Signed (u.d.chart.up i) (u.height i) := by
  have hh : Signed ((!u.ec i) == u.d.chart.up i) (u.entryH i) := by
    unfold entryH
    split
    · next he =>
      have hp : 0 < u.t i := by
        apply lt_of_le_of_ne (u.nonneg i)
        intro hz
        have hi := (u.at_zero i hz.symm).2
        rw [ec,hi] at he
        exact Bool.false_ne_true he
      exact (u.H_sign i).left hp
    exact u.H_sign i
  have hx := u.X_sign i
  have h := hh.mul hx
  have he : (((!u.ec i) == u.d.chart.up i) == (!u.ec i)) = u.d.chart.up i := by
    cases u.ec i <;> cases u.d.chart.up i <;> decide
  rw [he] at h
  have hy := h.right (inv_pos.mpr (mul_self_pos.mpr (u.X_ne i)))
  rw [height,show u.entryH i / u.X₀ i =
    u.entryH i * u.X₀ i * (u.X₀ i * u.X₀ i)⁻¹ by field_simp [u.X_ne i]]
  exact hy

theorem alternate (i : Fin 10) : 0 < (-1 : ℝ) ^ i.val * u.height i := by
  have h := u.height_sign i
  rw [u.positive,Chart.up] at h
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one i.val with he|he
  · rw [he,pow_zero,one_mul]
    rw [he] at h
    exact h
  rw [he,pow_one,neg_one_mul,neg_pos]
  rw [he] at h
  exact h

end Run
end
end SPR.N9.Limit

