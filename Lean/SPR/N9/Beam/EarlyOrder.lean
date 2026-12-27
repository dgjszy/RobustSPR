import SPR.N9.Beam.EarlyBalance
import SPR.N9.Beam.Alternate

/-!
# The denominators in the alternating products are strictly positive
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem Id : P.I P.L.d = P.S * P.D := rfl
theorem IB : P.I P.L.B = P.S * P.K := rfl
theorem Id₁ : P.I P.L.d < 1 :=
  (mul_lt_mul_of_pos_left P.D1 P.Sp).trans_eq (mul_one P.S) |>.trans P.S1
theorem IB₁ : P.I P.L.B < 1 :=
  (mul_lt_mul_of_pos_left P.K1 P.Sp).trans_eq (mul_one P.S) |>.trans P.S1
theorem Iη : 1 < P.I P.L.η * P.m :=
  P.Ib.symm.trans_lt (mul_lt_mul_of_pos_right (P.I_anti P.L.aη P.ηb) P.mp)
theorem Iρ : P.I P.L.η < P.I P.L.ρ := P.I_anti P.L.aρ P.L.ρη
theorem I₀p : 0 < P.I 0 := by rw [P.I₀]; exact mul_pos P.Sp P.Op
theorem I₀s : P.I 0 < P.step := by rw [P.I₀]; exact mul_lt_mul_of_pos_left P.Op' P.Sp

theorem A_pos {x : ℝ} (hx : P.b < x) : 0 < P.A x :=
  sub_pos.mpr ((mul_lt_mul_of_pos_right (P.I_anti P.ab hx) P.mp).trans_eq P.Ib)

theorem Aη : 0 < -P.A P.L.η := neg_pos.mpr (sub_neg.mpr P.Iη)
theorem Aρ : -P.A P.L.η < -P.A P.L.ρ :=
  neg_lt_neg (sub_lt_sub_left (mul_lt_mul_of_pos_right P.Iρ P.mp) _)

theorem M₀bounds : P.step < P.M₀ ∧ P.M₀ < P.I P.L.d := by
  unfold M₀
  constructor <;> linarith only [P.I_anti P.L.ad P.L.dh,P.I_anti P.L.ah P.L.hj,
    P.I_anti P.L.aj P.L.jl,P.I_anti P.L.al P.L.lz,P.I_step P.L.az]

theorem Mpos : 0 < P.M := add_pos (sub_pos.mpr P.M₀bounds.1) P.I₀p
theorem Md : P.M < P.I P.L.d := by
  unfold M
  linarith only [P.M₀bounds.2,P.I₀s]

theorem Nbounds : P.step < P.N ∧ P.N < P.I P.L.B := by
  unfold N
  constructor <;> linarith only [P.I_anti P.aB P.Bγ,P.I_anti P.aγ P.L.γL₃,
    P.I_anti P.aL₃ P.L₃δ,P.I_anti P.aδ P.δo,P.I_step P.ao]

theorem Mp : 0 < 1 - P.M * P.m := sub_pos.mpr
  ((mul_lt_mul_of_pos_right (P.Md.trans P.Id₁) P.mp).trans_eq (one_mul _) |>.trans P.m1)

theorem Np : 0 < 1 - P.N * P.m := sub_pos.mpr
  ((mul_lt_mul_of_pos_right (P.Nbounds.2.trans P.IB₁) P.mp).trans_eq (one_mul _) |>.trans P.m1)

theorem Δp : 0 < P.Δ := sub_pos.mpr (P.I_anti P.L.ac P.L.cπ)
theorem slope : 1 - P.Δ < P.M + P.N := by
  rw [P.earlyBalance.2]
  exact lt_add_of_pos_right _ (sub_pos.mpr P.Iρ)

end View

end
end SPR.N9.Beam

