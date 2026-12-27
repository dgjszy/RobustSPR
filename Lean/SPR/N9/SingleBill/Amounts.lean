import SPR.N9.SinglePremium.Transfer
import SPR.N9.SingleFifth.Bound

/-!
# Combining the x and v comparisons before estimating v

Both rows use the same interval (X,V). Their right sides cost D−X
and V−D, respectively. Thus the unknown D disappears upon addition.
-/

noncomputable section
namespace SPR.N9.SingleScale.Layout
variable (t : Layout)

def premium := SinglePremium.floor (Real.sqrt t.head)
def paid := t.premium * t.weight t.X * (t.I - t.X)
def xFee := t.paid / (t.V - t.X)
def baseFee := t.paid / t.X
def Y := 1 - t.v * t.X
def roomRate := (1 - t.H) * (1 - t.K)
def adjusted := 1 + t.offset / t.v
def fifthPrice := t.cross * (t.I * max t.firstBid t.lastBid) / t.adjusted

theorem XV : t.X < t.V := t.XD.trans t.DV
theorem XI : t.X < t.I := t.XT.trans t.TI
theorem vp' : 0 < t.v := one_pos.trans t.vp

theorem head_pos' : 0 < t.head :=
  mul_pos (div_pos (sub_pos.mpr (t.cw.trans (t.xw.trans t.xh))) t.hp)
    (div_pos (sub_pos.mpr (t.ew.trans (t.xw.trans t.xh))) t.hp)

theorem premium_pos : 0 < t.premium :=
  SinglePremium.floor_pos (Real.sqrt_pos.mpr t.head_pos')

theorem paid_pos : 0 < t.paid :=
  mul_pos (mul_pos t.premium_pos t.weight_pos) (sub_pos.mpr t.XI)

theorem xFee_pos : 0 < t.xFee := div_pos t.paid_pos (sub_pos.mpr t.XV)
theorem baseFee_pos : 0 < t.baseFee := div_pos t.paid_pos t.Xp

theorem Y_eq : t.Y = (t.x - t.v) / t.x := by
  have hx := t.xp
  rw [Y,X]
  field_simp

theorem Y_pos : 0 < t.Y := t.Y_eq.symm ▸ div_pos (sub_pos.mpr t.xv) t.xp
theorem Y_lt : t.Y < 1 := sub_lt_self 1 (mul_pos t.vp' t.Xp)

theorem room_le : t.roomRate ≤ 1 :=
  mul_le_one₀ (sub_le_self _ t.Hp.le) (sub_nonneg.mpr (t.KH.trans
    (t.HM.trans t.M1)).le) (sub_le_self _ t.Kp.le)

theorem adjusted_pos : 0 < t.adjusted :=
  add_pos one_pos (div_pos t.offset_pos t.vp')

theorem fifth_pos : 0 < t.fifthPrice :=
  div_pos (mul_pos t.cross_pos (mul_pos t.Ip (t.first_pos.trans_le
    (le_max_left _ _)))) t.adjusted_pos

theorem Y_mul : t.Y * t.V = t.V - t.X := by
  have hv := t.vp'
  rw [Y,V]
  field_simp

theorem balance : t.baseFee * (1 - t.Y) = t.xFee * t.Y := by
  have hX := t.Xp
  have hy := t.Y_pos
  have hv := t.Vp
  rw [baseFee,xFee,← t.Y_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_eq_div_iff hX.ne' (mul_pos hy hv).ne']
  linarith only [congrArg (fun z => t.paid * t.Y * z) t.Y_mul]

theorem lean_eq :
    t.lean = t.Y * (1 - t.roomRate * (1 - t.Y)) + (1 - t.Y) * t.H * t.K := by
  have hp := t.hp
  have hx := t.xp
  have hb := t.βp
  rw [lean,Y,roomRate,X,H,K]
  field_simp
  ring

end SPR.N9.SingleScale.Layout
end
