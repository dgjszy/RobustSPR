import SPR.N9.PairCone.Arm

/-!
# Strict denominators in either direction
-/
namespace SPR.N9.PairCone
noncomputable section

namespace Arm
variable (P : Arm)

theorem dp : 0 < P.d := add_pos P.Dp P.cp
theorem ap : 0 < P.a := add_pos P.tp P.wp
theorem bp : 0 < P.b := add_pos (add_pos P.ap P.rp) P.jp
theorem up : 0 < P.u := add_pos P.tp P.cp
theorem Up : 0 < P.U := add_pos P.bp P.cp
theorem vp : 0 < P.v := add_pos P.dp P.tp
theorem Vp : 0 < P.V := add_pos P.dp P.bp
theorem Lp : 0 < P.L := add_pos (add_pos P.ap P.cp) P.rp
theorem Mp : 0 < P.M := add_pos (add_pos P.dp P.ap) P.rp
theorem dv : P.d < P.v := lt_add_of_pos_right _ P.tp
theorem vM : P.v < P.M := by
  unfold M v a
  linarith only [P.wp,P.rp]
theorem MV : P.M < P.V := by
  unfold M V b
  linarith only [P.jp]
theorem vV : P.v < P.V := P.vM.trans P.MV
theorem vZ : P.v ≤ P.Z := by unfold Z; split; exact P.vV.le; exact le_rfl
theorem ZV : P.Z ≤ P.V := by unfold Z; split; exact le_rfl; exact P.vV.le
theorem Zp : 0 < P.Z := P.vp.trans_le P.vZ
theorem yp : 0 < P.y := by unfold y; split; exact P.Up; exact P.up
theorem hV : P.h ≤ P.V := by unfold h; split; exact P.MV.le; exact le_rfl
theorem hZ : P.h*P.Z ≤ P.V*P.M := by
  unfold h Z
  split
  · exact (mul_comm _ _).le
  · exact mul_le_mul_of_nonneg_left P.vM.le P.Vp.le
theorem Bp : 0 < P.B :=
  add_pos (mul_pos (add_pos P.ap P.cp) P.vp) (mul_pos P.wp P.yp)
theorem Hp : 0 < P.H :=
  mul_pos (mul_pos (mul_pos P.cp (pow_pos P.dp _)) P.Lp) P.Mp
theorem positive : 0 < P.factor := by unfold factor; split; exact pow_pos P.bp _; norm_num
theorem slope : 0 ≤ P.rate := by unfold rate; split; exact P.ap.le; norm_num
theorem Qp : 0 < P.Q := by
  unfold Q
  split
  · exact mul_pos P.bp (add_pos P.rp P.jp)
  · norm_num

theorem Tp : 0 < P.T := by
  have hc : 0 < P.C := add_pos_of_pos_of_nonneg (mul_pos P.Qp P.Bp)
    (mul_nonneg P.slope (add_nonneg (mul_nonneg (sub_nonneg.mpr P.ZV) P.Bp.le)
      (mul_pos (mul_pos P.wp P.yp) P.Zp).le))
  exact mul_pos (mul_pos P.Up P.Vp) hc

theorem Jp : 0 < P.J := by
  have hn : 0 < P.n := mul_pos (add_pos_of_pos_of_nonneg P.Qp
    (mul_nonneg P.slope (sub_nonneg.mpr P.vV.le))) P.wp
  exact mul_pos (mul_pos (mul_pos hn P.Up) P.yp) P.Vp

end Arm

end
end SPR.N9.PairCone
