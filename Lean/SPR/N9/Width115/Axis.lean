import SPR.N9.Pair115.Single

/-!
# A pair of true quartics, with no common-leading-coefficient restriction
-/
namespace SPR.N9.Width115
noncomputable section

open Polynomial SPR.N8

/-- A translated physical axis is not required. The coefficients below belong to
the original nonnegative half-axis. -/
structure Axis where
  α : ℝ
  ρ : ℝ
  π : ℝ
  i : ℝ
  k : ℝ
  γ : ℝ
  δ : ℝ
  n : ℝ
  g : ℝ
  p : ℝ
  E : ℝ[X]
  gp : 0 < g
  pp : 0 < p
  ap : 0 < α
  ar : α < ρ
  rp : ρ < π
  pi : π < i
  ik : i < k
  kg : k < γ
  gd : γ < δ
  dn : δ < n
  width : Middle.Width E
  actual : ∀ t, E.eval t =
    g*((t-ρ)*(t-π)*(t-γ)*(t-δ))-p*((t-α)*(t-i)*(t-k)*(t-n))

namespace Axis
variable (D : Axis)

def gap := D.α+D.i-D.ρ-D.π
def prod := (D.ρ-D.α)*(D.π-D.α)
def rest := D.gap*(D.γ-D.i)-D.prod

theorem prod_pos : 0 < D.prod := mul_pos (sub_pos.mpr D.ar) (sub_pos.mpr (D.ar.trans D.rp))
theorem ai : D.α < D.i := D.ar.trans (D.rp.trans D.pi)
theorem ig : D.i < D.γ := D.ik.trans D.kg
theorem id' : D.i < D.δ := D.ig.trans D.gd

theorem first_diff :
    D.E.eval D.i-D.E.eval D.α = D.g*(D.i-D.α)*
      (D.gap*(D.γ-D.i)*(D.δ-D.i) - D.prod*(D.γ+D.δ-D.α-D.i)) := by
  rw [D.actual,D.actual]
  unfold gap prod
  ring

theorem rest_pos : 0 < D.rest := by
  have he := sub_nonneg.mpr (D.width.mono D.ap.le D.ai.le)
  rw [D.first_diff] at he
  replace he := nonneg_of_mul_nonneg_right he (mul_pos D.gp (sub_pos.mpr D.ai))
  apply pos_of_mul_pos_left _ (sub_pos.mpr D.id').le
  unfold rest
  linarith only [he,mul_pos D.prod_pos (sub_pos.mpr (D.ai.trans D.ig))]

theorem gap_pos : 0 < D.gap :=
  pos_of_mul_pos_left (D.prod_pos.trans (sub_pos.mp D.rest_pos)) (sub_pos.mpr D.ig).le

end Axis

end
end SPR.N9.Width115
