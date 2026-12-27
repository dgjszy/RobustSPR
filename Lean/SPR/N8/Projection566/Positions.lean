import SPR.N8.Projection566.Profile

/-!
# Ordering the reciprocals and terminal fractions
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem Xp : 0 < P.X := one_div_pos.mpr P.src.xp
theorem XI : P.X < P.I := one_div_lt_one_div_of_lt P.src.ip P.src.ix
theorem Ip : 0 < P.I := P.Xp.trans P.XI
theorem I1 : P.I < 1 := (div_lt_one P.src.ip).mpr P.src.wi
theorem XD : P.X < P.D := one_div_lt_one_div_of_lt P.src.dp P.src.dx
theorem DV : P.D < P.V := one_div_lt_one_div_of_lt P.src.vp P.src.vd
theorem VI : P.V < P.I := one_div_lt_one_div_of_lt P.src.ip P.src.iv
theorem Dp : 0 < P.D := P.Xp.trans P.XD
theorem Vp : 0 < P.V := P.Dp.trans P.DV
theorem X1 : P.X < 1 := P.XI.trans P.I1
theorem V1 : P.V < 1 := P.VI.trans P.I1
theorem gV : P.g*P.V < 1 := by
  rw [V, mul_one_div, div_lt_one P.src.vp]
  exact P.src.sv
theorem gD : P.g*P.D < 1 := (mul_lt_mul_of_pos_left P.DV P.gp).trans P.gV
theorem gX : P.g*P.X < 1 := (mul_lt_mul_of_pos_left P.XD P.gp).trans P.gD
theorem Np : 0 < P.N := one_div_pos.mpr P.src.np
theorem Nκ : P.N < P.κ := one_div_lt_one_div_of_lt P.src.kp P.src.kn
theorem κX : P.κ < P.X := one_div_lt_one_div_of_lt P.src.xp P.src.xk
theorem κp : 0 < P.κ := P.Np.trans P.Nκ
theorem NX : P.N < P.X := P.Nκ.trans P.κX
theorem N1 : P.N < 1 := P.NX.trans P.X1
theorem κ1 : P.κ < 1 := P.κX.trans P.X1
theorem Kp : 0 < P.K := z_pos P.src.xp.le P.src.xk
theorem KH : P.K < P.H := z_lt P.src.xp P.src.kp P.src.kh
theorem HM : P.H < P.M := z_lt P.src.xp (P.src.xp.trans P.src.xh) P.src.hn
theorem MZ : P.M < P.Z := z_lt P.src.xp P.src.np P.src.nδ
theorem Z1 : P.Z < 1 := z_one P.src.xp (P.src.xp.trans P.src.xδ)
theorem Hp : 0 < P.H := P.Kp.trans P.KH
theorem Mp : 0 < P.M := P.Hp.trans P.HM
theorem Zp : 0 < P.Z := P.Mp.trans P.MZ
theorem M1 : P.M < 1 := P.MZ.trans P.Z1

theorem N_eq : P.N = P.X*(1-P.M) := by
  have hx := P.src.xp
  have hn := P.src.np
  unfold N X M z
  field_simp
  ring

theorem κ_eq : P.κ = P.X*(1-P.K) := by
  have hx := P.src.xp
  have hk := P.src.kp
  unfold κ X K z
  field_simp
  ring

theorem δ_eq : 1/P.src.δ = P.X*(1-P.Z) := by
  have hx := P.src.xp
  have hd := P.src.xp.trans P.src.xδ
  unfold X Z z
  field_simp
  ring

end Profile

end
end SPR.N8.Projection566
