import SPR.N9.LongPair.Places

/-!
# Degrees and positive leading readings for both corners
-/
namespace SPR.N9.LongPair.Chart
noncomputable section

open Polynomial Bands Ratio Shift
variable (C : Chart)

open SPR.General.Loss SPR.General.RadiusBound

theorem square_bound : (C.F false*C.H false).natDegree ≤ 8 :=
  natDegree_mul_le.trans (Nat.add_le_add (edge_degree C.R.ref.stable _ _).le
    (edge_degree C.R.ref.stable _ _).le)

theorem sheet_bound (u : Bool) : (C.sheet u u).natDegree ≤ 9 := by
  have he : C.Xw.natDegree ≤ 4 := evenAxis_degree_le C.R.ref.degree
  have ho : C.Vw.natDegree ≤ 5 := block_degree C.R.ref true (top := false) (by simp)
  apply natDegree_add_le_of_degree_le
  · exact natDegree_mul_le.trans ((Nat.add_le_add he (edge_degree C.R.ref.stable _ _).le).trans
      (by decide))
  exact natDegree_mul_le.trans (Nat.add_le_add ho (edge_degree C.R.ref.stable _ _).le)

theorem j_bound : C.J.natDegree ≤ 8 := Coupled.degree_bound _ _ _ _ _ _ _ _ _

theorem bound : C.Lp.natDegree ≤ 17 :=
  natDegree_add_le_of_degree_le
    (natDegree_mul_le.trans (Nat.add_le_add C.square_bound (C.sheet_bound true)))
    (natDegree_mul_le.trans (Nat.add_le_add C.j_bound (C.sheet_bound false)))

theorem edge_pos₄ (e u : Bool) : 0 < (edge C.box e u).coeff 4 := by
  simpa only [leadingCoeff,edge_degree C.R.ref.stable] using edge_lead C.R.ref.stable e u

theorem sheet_rise (u : Bool) : 0 < (C.sheet u u).coeff 9 := by
  have he : C.Xw.natDegree ≤ 4 := evenAxis_degree_le C.R.ref.degree
  have ho : C.Vw.natDegree ≤ 5 := block_degree C.R.ref true (top := false) (by simp)
  have hx : 0 < C.Vw.coeff 5 := by
    change 0 < (X * oddAxis C.num).coeff (4+1)
    rw [coeff_X_mul,coeff_oddAxis]
    exact mul_pos (by norm_num) (C.R.positive_top C.ht)
  have hd := natDegree_mul_le.trans
    (Nat.add_le_add he (edge_degree C.R.ref.stable false u).le)
  change 0 < (C.Xw * edge C.box false u + C.Vw * edge C.box true u).coeff 9
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4+4 < 9)),
    zero_add]
  change 0 < (C.Vw * edge C.box true u).coeff (5+4)
  rw [coeff_mul_add_eq_of_natDegree_le ho
      (edge_degree C.R.ref.stable _ _).le]
  exact mul_pos hx (C.edge_pos₄ _ _)

end
end SPR.N9.LongPair.Chart
