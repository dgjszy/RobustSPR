import Mathlib.Analysis.Polynomial.Basic
import SPR.N8.Bridge115.Residual

/-!
# The two roots of the quadratic remainder bracket the linear zero
-/

namespace SPR.N8.Bridge115

noncomputable section

open Polynomial Five

namespace Data.Reduction

variable {D : Data} (Q : D.Reduction)

open Filter

theorem later (t : ℝ) : ∃ v, t < v ∧ 0 < Q.B v := by
  obtain ⟨P, hd, hc, hv⟩ := Q.shape
  have hn : P.natDegree = 2 :=
    hd.antisymm (le_natDegree_of_ne_zero (hc.symm ▸ D.cut_pos.ne' : P.coeff 2 ≠ 0))
  have hp : 0 < P.leadingCoeff := by rw [leadingCoeff, hn, hc]; exact D.cut_pos
  have he : 0 < P.degree := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hp.ne'), hn]
    norm_num
  exact ((eventually_gt_atTop t).and
    ((P.tendsto_atTop_of_leadingCoeff_nonneg he hp.le).eventually_gt_atTop 0)).exists.imp
    (fun v h => ⟨h.1, (hv v).symm ▸ h.2⟩)

theorem neg {t : ℝ} (hx : D.x < t) (hr : D.R t = 0) : Q.B t < 0 := by
  have ht := D.τx.trans hx
  have hv : 0 < D.V t := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hx)
  apply neg_of_mul_neg_right _ hv.le
  rw [← Q.cut, hr]
  exact sub_neg.mpr (D.wide _ ht.le)

theorem negθ : Q.B D.θ < 0 := Q.neg D.xθ (by simp [R, D.line])

theorem interval :
    ∃ β ν, D.b < β ∧ β < D.θ ∧ D.θ < ν ∧ D.m < ν ∧ Q.B β = 0 ∧ Q.B ν = 0 := by
  have hb : 0 < Q.B D.b := by
    have hv : D.V D.b < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr D.τb) (sub_neg.mpr D.bx)
    apply pos_of_mul_neg_right _ hv.le
    rw [← Q.cut, show D.R D.b = 0 by simp [R, U]]
    exact sub_neg.mpr (D.wide _ D.τb.le)
  obtain ⟨β, hβ, hb', hz⟩ := Q.shape.down (D.bx.trans D.xθ) hb Q.negθ
  have hu : Q.B (max D.m D.θ) < 0 := by
    rcases max_choice D.m D.θ with h | h
    · rw [h]
      exact Q.neg D.xm (by simp [R, U])
    · rw [h]
      exact Q.negθ
  obtain ⟨v, hv, hv'⟩ := Q.later (max D.m D.θ)
  obtain ⟨ν, hν, _, hz'⟩ := Q.shape.root hv hu hv'
  exact ⟨β, ν, hβ, hb', (max_lt_iff.mp hν).2, (max_lt_iff.mp hν).1, hz, hz'⟩

end Data.Reduction

end
end SPR.N8.Bridge115
