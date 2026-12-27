import SPR.N8.Chord.Penalty

/-!
# Using the common third-root price twice

The combined change is still smaller than the original price. Extend
the two-factor product to Y and use the strict product bound on I K.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

def charge := P.cost+P.penalty*(P.v+P.w)
def limit := (P.p-P.invA*P.Y)*(P.Y-P.R/P.p/P.Y)*(1-P.q)

theorem charge_le (hs : P.switched = true) :
    P.charge ≤ (1 / P.G - P.invA) * (P.v + P.w / (1 - P.G)) := by
  have h := add_le_add (mul_le_mul_of_nonneg_right (P.first_coeff hs) P.vp)
    (mul_le_mul_of_nonneg_right (P.last_coeff hs) P.wp)
  rw [mul_add,mul_div_left_comm,mul_comm P.w]
  unfold charge cost
  linarith only [h]

private theorem extend (hs : P.switched = true) :
    (P.p - P.invA * P.G) * (P.G - P.I) < (P.p - P.invA * P.Y) * (P.Y - P.I) := by
  have hx : 2-P.I < P.p := by
    apply lt_of_mul_lt_mul_left _ P.pp.le
    linarith only [P.pI,sq_nonneg (P.p-1)]
  have hy : 0 < P.p-P.invA*P.Y-P.invA*(P.G-P.I) := by
    linarith only [hx,P.Y1,P.G1,mul_lt_of_lt_one_left (sub_pos.mpr P.IG) P.l1,
      mul_lt_of_lt_one_left P.Yp P.l1]
  linarith only [mul_pos (sub_pos.mpr (P.GY hs)) hy]

theorem charge_lt (hs : P.switched = true) : P.charge < P.limit := by
  have ht := (div_lt_one P.Gp).mpr P.KG
  have hx : P.R/P.p/P.Y < P.I := by
    rw [div_lt_iff₀ P.Yp,div_lt_iff₀ P.pp]
    apply P.FK.trans
    exact (mul_lt_mul_of_pos_left P.KY (mul_pos P.pp P.Ip)).trans_eq (by ring)
  have hp := sub_pos.mpr ((mul_lt_of_lt_one_right P.lp P.Y1).trans P.p_inv)
  have hi := P.IX.trans P.XY
  have hc : P.q < P.K/P.G := (lt_div_iff₀ P.Gp).mpr P.qG
  refine (P.charge_le hs).trans_lt (P.curved.trans ?_)
  refine lt_trans (mul_lt_mul_of_pos_right (P.extend hs) (sub_pos.mpr ht)) ?_
  refine lt_trans (mul_lt_mul_of_pos_left (sub_lt_sub_left hc 1)
    (mul_pos hp (sub_pos.mpr hi))) ?_
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left hx P.Y) hp)
    (sub_pos.mpr P.q1)

end
end SPR.N8.Back.Expanded
