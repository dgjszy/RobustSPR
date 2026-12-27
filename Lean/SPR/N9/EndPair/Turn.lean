import SPR.N9.EndPair.Axes

/-!
# Carry the comparison and both ordinary widths before reversal
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

abbrev D := C.M.D

def J := C.D.P false * (C.D.A false false * C.D.A false true) *
    (C.D.A true false + C.D.A true true) +
    X * C.D.P true * (C.D.A true false * C.D.A true true) *
      (C.D.A false false + C.D.A false true)

theorem turn {t : ℝ} (h : 0 < t) :
    C.base.eval t⁻¹ = t⁻¹^17 * C.J.eval t := by
  simp only [base,Xw,Vw,H,F,A,Data.flip,Bool.not_false,Bool.not_true,J,D,eval_mul,eval_add,eval_X,
    reflected (C.M.deg _) h,reflected (C.M.edge _ _) h]
  field_simp
  ring

theorem gap (e : Bool) {t : ℝ} (ht : 0 ≤ t) :
    (C.D.A e false).eval t < (C.D.A e true).eval t := by
  apply sub_pos.mp
  rw [← eval_sub]
  change 0 < (C.D.W e).eval t
  rw [eval_eq_sum_range,Finset.sum_range_succ']
  simp only [pow_zero,mul_one]
  exact add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (C.M.widths _ _) (pow_nonneg ht _))
    (C.M.margin _ _ (by cases e <;> decide))

theorem other (e u : Bool) (k : Fin 4) :
    Signed (!u) ((C.D.A e (!u)).eval (C.D.z e u k)) := by
  have h := C.gap e (show 0 ≤ C.D.z e u k from C.M.z0.ge.trans
    (by
      by_cases hz : level e k = 1
      · have ha : e = false ∧ k = 0 := by
          cases e <;> fin_cases k <;> first | decide | contradiction
        obtain ⟨rfl,rfl⟩ := ha
        cases u
        · exact le_rfl
        exact (C.M.order false 0).le
      exact (C.M.bands false false e u 0 k (by unfold level at *; simp only [Bool.toNat_false]; omega)).le))
  have hz := C.M.root e u k
  cases u
  · exact hz.symm.trans_lt h
  exact h.trans_eq hz

end Chart

end
end SPR.N9.EndPair
