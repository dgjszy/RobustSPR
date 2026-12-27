import SPR.N9.SixBox.Data
import SPR.N8.Dyadic.Interval

/-!
# Order and the positive denominators in the real tests
-/
namespace SPR.N9.SixBox
noncomputable section

namespace Point
variable (P : Point)
theorem hp : 0 < P.H := by linarith only [P.half]
theorem bp : 0 < P.B := P.hp.trans P.hb
theorem dp : 0 < P.D := P.bp.trans P.bd
theorem b1 : P.B < 1 := P.bd.trans P.d1
theorem h1 : P.H < 1 := P.hb.trans P.b1
theorem tb : P.T < P.B := P.th.trans P.hb
theorem t1 : P.T < 1 := P.th.trans P.h1
theorem ap : 0 < P.b := P.ep.trans P.eb
theorem a1 : P.b < 1 := P.bx.trans P.x1
theorem xp : 0 < P.x := P.ap.trans P.bx
theorem ek : 0 < P.e := sub_pos.mpr (P.eb.trans P.bx)
theorem bk : P.B < P.k := by unfold k; linarith only [P.tb]
theorem kp : 0 < P.k := P.bp.trans P.bk
theorem gg : 1 + P.B < P.g := by unfold g; linarith only [P.th]
theorem gp : 0 < P.g := (add_pos one_pos P.bp).trans P.gg
theorem mp : 0 < P.M := add_pos (div_pos P.tp P.hp) (div_pos P.tp P.dp)
theorem tn : 0 ≤ P.t := le_max_left _ _
theorem bD : P.D * P.b < 1 :=
  mul_lt_one_of_nonneg_of_lt_one_right P.d1.le P.ap.le P.a1
theorem bB : P.B * P.b < 1 :=
  mul_lt_one_of_nonneg_of_lt_one_right P.b1.le P.ap.le P.a1
theorem xD : P.D * P.x < 1 :=
  mul_lt_one_of_nonneg_of_lt_one_right P.d1.le P.xp.le P.x1
theorem zp : 0 < P.Z :=
  one_div_pos.mpr (add_pos (add_pos (one_div_pos.mpr (sub_pos.mpr P.a1))
    (div_pos P.dp (sub_pos.mpr P.bD))) (div_pos P.kp (sub_pos.mpr P.bB)))
theorem zs : P.Z < 1 - P.b := by
  have h := add_pos (div_pos P.dp (sub_pos.mpr P.bD)) (div_pos P.kp (sub_pos.mpr P.bB))
  unfold Z width
  rw [add_assoc]
  exact (one_div_lt_one_div_of_lt (one_div_pos.mpr (sub_pos.mpr P.a1))
    (lt_add_of_pos_right _ h)).trans_eq (one_div_one_div _)
theorem sp : 0 < P.s := add_pos P.ap P.zp
theorem s1 : P.s < 1 := by unfold s; linarith only [P.zs]
theorem z1 : P.Z < 1 := P.zs.trans (sub_lt_self 1 P.ap)
theorem yp : 0 < P.Y := div_pos (sub_pos.mpr P.s1) P.zp
theorem z_id : P.Z = (1 - P.b) / (1 + P.Y) := by
  have hp := P.zp
  rw [eq_div_iff (add_pos one_pos P.yp).ne',Y,s]
  field_simp
  ring
end Point

end
end SPR.N9.SixBox
