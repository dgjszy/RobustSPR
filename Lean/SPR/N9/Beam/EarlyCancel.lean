import SPR.N9.Beam.EarlyOrder

/-!
# Two alternating products and cancellation of the reversed first pair
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem even_pair : 0 < P.pair P.L.h P.L.l :=
  mul_pos (P.A_pos P.bh) (P.A_pos (P.bh.trans (P.L.hj.trans P.L.jl)))
theorem true_pair : 0 < P.pair P.L.γ P.L.δ :=
  mul_pos (P.A_pos (P.bh.trans P.hγ)) (P.A_pos (P.bh.trans (P.L.hN.trans P.L.Nδ)))
theorem Ac : 0 < P.A P.L.c := P.A_pos P.bc
theorem Aπ : 0 < P.A P.L.π := P.A_pos (P.bc.trans P.L.cπ)
theorem A₀ : 0 < P.A 0 := sub_pos.mpr
  ((mul_lt_mul_of_pos_right (P.I₀s.trans P.step_one) P.mp).trans_eq (one_mul _) |>.trans P.m1)
theorem even_bound : P.A 0 * P.triple P.L.d P.L.j P.L.z ≤
    P.earlyAxis.m * P.pair P.L.h P.L.l * (1 - P.M * P.m) := by
  have h : P.triple P.L.d P.L.j P.L.z ≤ P.pair P.L.h P.L.l * (1 - P.M₀ * P.m) :=
    five P.Id₁ (P.I_anti P.L.ad P.L.dh) (P.I_anti P.L.ah P.L.hj)
      (P.I_anti P.L.aj P.L.jl) (P.I_anti P.L.al P.L.lz) P.mp P.m1
  refine (mul_le_mul_of_nonneg_left h P.A₀.le).trans ?_
  rw [P.Im,mul_left_comm,mul_comm (P.A 0),mul_comm _ (P.pair P.L.h P.L.l),mul_assoc]
  exact mul_le_mul_of_nonneg_left (suppress P.M₀bounds.1 P.I₀s P.m) P.even_pair.le

theorem true_bound : P.triple P.L.B P.L.L₃ P.L.o ≤
    P.pair P.L.γ P.L.δ * (1 - P.N * P.m) :=
  five P.IB₁ (P.I_anti P.aB P.Bγ) (P.I_anti P.aγ P.L.γL₃)
    (P.I_anti P.aL₃ P.L₃δ) (P.I_anti P.aδ P.δo) P.mp P.m1

theorem shrink :
    (1 - P.m) * P.A P.L.π < P.A P.L.c * (1 - P.M * P.m) * (1 - P.N * P.m) := by
  have hp := mul_pos P.earlyAxis.mp P.even_pair
  have hr : 0 < P.triple P.L.B P.L.L₃ P.L.o :=
    mul_pos (mul_pos (P.A_pos (P.bv.trans P.vB)) (P.A_pos ((P.bh.trans P.hγ).trans P.L.γL₃)))
      (P.A_pos ((P.bh.trans (P.L.hN.trans P.L.Nδ)).trans P.δo))
  apply lt_of_mul_lt_mul_right _ hp.le
  apply lt_of_mul_lt_mul_right _ P.true_pair.le
  apply lt_of_mul_lt_mul_right _ P.Aη.le
  refine (mul_lt_mul_of_pos_left P.Aρ (mul_pos
    (mul_pos (mul_pos (sub_pos.mpr P.m1) P.Aπ) hp) P.true_pair)).trans_le ?_
  rw [P.earlyBalance.1]
  apply mul_le_mul_of_nonneg_right _ P.Aη.le
  have he := mul_le_mul (mul_le_mul_of_nonneg_left P.even_bound P.Ac.le)
    P.true_bound hr.le (mul_pos P.Ac (mul_pos hp P.Mp)).le
  exact he.trans_eq (by ac_rfl)

end View

end
end SPR.N9.Beam

