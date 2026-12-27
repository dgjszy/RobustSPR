import SPR.N9.SevenRate.Bend
import SPR.N9.Ratio.Peel
import SPR.N9.Ratio.Cubic

/-!
# The other three contacts leave one common cubic
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

abbrev upper := M.D.Q true false

theorem upper_sheet : Sheet M.upper 9 := by
  refine ⟨?_,M.nonneg _ _⟩
  exact natDegree_add_le_of_le ((natDegree_mul_le.trans
    (Nat.add_le_add (M.deg false) (M.edge false true))).trans (by decide : 4+4≤9))
    (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_X_le) (M.deg true))) (M.edge true false)))

theorem obtain_upper : ∃ J, Peel M.upper J M.b M.u M.w :=
  M.upper_sheet.peel (M.pos 1 (by decide)) M.bu M.uw
    (M.contact 1) (M.contact 2) (M.contact 6)

theorem positive_width (e : Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 < (M.D.W e).eval t := by
  have h := M.margin e 0 (by cases e <;> decide)
  rw [coeff_zero_eq_eval_zero] at h
  exact h.trans_le (M.mono_width e le_rfl ht)

theorem at_low {t : ℝ} (ht : (M.reduced false).eval t = 0) :
    M.upper.eval t = M.Xw.eval t*M.E.eval t := by
  rw [reduced,eval_add,eval_mul,eval_mul] at ht
  have h : M.upper = M.Xw*M.F true + X*M.Cw*M.H false := rfl
  have he : M.E = M.F true - X*M.G := by rw [E,Data.W,Model.low M]
  rw [h,he,eval_add,eval_mul,eval_mul,eval_mul,eval_X,eval_sub,eval_mul,eval_X]
  linear_combination t*ht

theorem at_high {t : ℝ} (ht : (M.D.Q true true).eval t = 0) :
    M.upper.eval t = -(t*M.Cw.eval t*M.Dₒ.eval t) := by
  unfold upper Data.Q Cw Dₒ Data.W at *
  simp only [eval_add,eval_mul,eval_X,eval_sub] at ht ⊢
  linear_combination ht

end
end SPR.N9.LastSeven.Face
