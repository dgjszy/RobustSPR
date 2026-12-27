import SPR.N9.Windows.Data
import SPR.N8.Orientation.Axes

/-!
# Exact reversal of the two cubic blocks

The sign changes exchange both endpoints. Widths are reflected
as quartics even if the leading term of one is missing.
-/

namespace SPR.N9.Windows.Data

open Polynomial SPR.N8.View

variable {D : Data} {x : ℝ} {k : ℕ} {P : ℝ[X]}

noncomputable def invert (D : Data) : Data :=
  ⟨-(D.B.reflect 3),-(D.G.reflect 3),
    fun j ↦ -((D.T (!j)).reflect 4), fun j ↦ -((D.A (!j)).reflect 4)⟩

theorem first_invert (D : Data) : D.invert.first = D.second.reflect 4 := by
  simp [invert,first,second,sub_eq_add_neg,add_comm]

theorem second_invert (D : Data) : D.invert.second = D.first.reflect 4 := by
  simp [invert,first,second,sub_eq_add_neg,add_comm]

theorem sheet_invert (h : D.Valid) (j k : Bool) :
    D.invert.sheet j k = (D.sheet (!k) (!j)).reflect 7 := by
  rw [sheet,sheet,reflect_add,show 7 = 3+4 from rfl,reflect_mul _ _ h.g (h.a _),
    reflect_mul _ _ h.b (h.t _)]
  simp [invert,add_comm]

theorem inv_eval (hd : P.natDegree ≤ k) (hx : 0 < x) :
    (P.reflect k).eval x = x ^ k * P.eval x⁻¹ := by
  simpa only [inv_inv] using reflected hd (inv_pos.mpr hx)

theorem invert_valid (h : D.Valid) (hp : ∀ x, 0 < x → 0 < D.second.eval x) :
    D.invert.Valid := by
  refine ⟨?_,?_,fun j ↦ ?_,fun j ↦ ?_,?_,?_,?_,?_⟩
  · rw [invert,natDegree_neg]
    exact natDegree_reflect_le.trans (max_le le_rfl h.b)
  · rw [invert,natDegree_neg]
    exact natDegree_reflect_le.trans (max_le le_rfl h.g)
  · rw [invert,natDegree_neg]
    exact natDegree_reflect_le.trans (max_le le_rfl (h.t _))
  · rw [invert,natDegree_neg]
    exact natDegree_reflect_le.trans (max_le le_rfl (h.a _))
  · intro j k x hx
    rw [sheet_invert h,inv_eval (h.spectrum _ _).degree hx]
    exact mul_nonneg (pow_nonneg hx.le _) (h.nonneg _ _ _ (inv_pos.mpr hx))
  · intro k
    rw [first_invert,coeff_reflect]
    exact h.e _
  · intro k
    rw [second_invert,coeff_reflect]
    exact h.d _
  intro x hx
  rw [first_invert,inv_eval h.second hx]
  exact mul_pos (pow_pos hx _) (hp _ (inv_pos.mpr hx))

theorem reverse_zero (hd : P.natDegree ≤ k) (hx : 0 < x) (hz : P.eval x = 0) :
    (-(P.reflect k)).eval x⁻¹ = 0 := by
  rw [eval_neg,reflected hd hx,hz,mul_zero,neg_zero]

theorem reverse_sign (hd : P.natDegree ≤ k) (hx : 0 < x) (hz : P.eval x < 0) :
    0 < (-(P.reflect k)).eval x⁻¹ := by
  rw [eval_neg,reflected hd hx]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr hx) _) hz)

theorem reverse_contact (h : D.Valid) (j k : Bool) (hx : 0 < x)
    (he : (D.sheet (!k) (!j)).eval x = 0) :
    (D.invert.sheet j k).eval x⁻¹ = 0 := by
  rw [sheet_invert h,reflected (h.spectrum _ _).degree hx,he,mul_zero]

end SPR.N9.Windows.Data
