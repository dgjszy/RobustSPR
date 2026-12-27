import SPR.N9.Opposed.Odd

/-!
# The last row of region six uses the very same width
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)


theorem edge_l {a : ℝ} (h : a < L.u) :
    (L.p-a)*L.right L.p = (L.v-a)*(L.right L.p+L.left a) := by
  have hf := L.rfac L.vp
  rw [mul_neg] at hf
  rw [mul_add,L.lfac h]
  linarith only [hf]

theorem edge_r {a : ℝ} (h : L.v < a) :
    (L.p-a)*L.right L.p = (L.v-a)*(L.right L.p-L.right a) := by
  have hf := L.rfac L.vp
  rw [mul_neg] at hf
  rw [sub_eq_add_neg (L.right L.p),mul_add,L.rfac h]
  linarith only [hf]

theorem Vp : L.V < L.p := L.VN.trans (L.Nδ.trans L.δp)
theorem Bp : L.B < L.p := L.Bk.trans (L.ky.trans (L.yV.trans L.Vp))

theorem outer_ratio :
    -L.H.eval L.p * L.right L.p ^ 4 = -L.H.eval L.v *
      ((L.right L.p + L.left L.η) * (L.right L.B-L.right L.p) *
       (L.right L.V-L.right L.p) * (L.right L.p-L.right L.o)) := by
  rw [L.ok.edge_eval true false,L.ok.edge_eval true false]
  calc
    _ = -L.H.coeff 4 * (((L.p-L.η)*L.right L.p) * ((L.p-L.B)*L.right L.p) *
        ((L.p-L.V)*L.right L.p) * ((L.p-L.o)*L.right L.p)) := by
      unfold H η B V o
      ring
    _ = _ := by
      rw [L.edge_l L.ηu,L.edge_r L.vB,L.edge_r L.vV,L.edge_r L.vo]
      unfold H η B V o
      ring

theorem fee_right :
    L.D₁.eval L.p * L.right L.p ^ 4 < L.D₁.eval L.v *
      ((L.right L.p + L.left L.η) * (L.right L.x-L.right L.p) *
       (L.right L.y-L.right L.p) * (L.right L.p-L.right L.o)) := by
  have h₀ := add_pos (L.rplus L.vp) (L.lpos L.ηu)
  have h₁ := sub_pos.mpr (L.rmono L.vB L.Bp)
  have h₂ := sub_pos.mpr (L.rmono L.vV L.Vp)
  have h₃ := sub_pos.mpr (L.rmono L.vp L.po)
  refine (mul_lt_mul_of_pos_right L.late_odd (pow_pos (L.rplus L.vp) 4)).trans
    (L.outer_ratio.trans_lt ?_)
  apply mul_lt_mul L.middle_odd _ (mul_pos (mul_pos (mul_pos h₀ h₁) h₂) h₃)
    (L.ok.pos true _ L.vpos).le
  apply le_of_lt
  apply mul_lt_mul_of_pos_right _ h₃
  exact mul_lt_mul (mul_lt_mul_of_pos_left (sub_lt_sub_right (L.rmono L.vx L.xB) _) h₀)
    (sub_lt_sub_right (L.rmono L.vy L.yV) _).le h₂
    (mul_pos h₀ (h₁.trans (sub_lt_sub_right (L.rmono L.vx L.xB) _))).le

end Layout

end
end SPR.N9.Opposed

