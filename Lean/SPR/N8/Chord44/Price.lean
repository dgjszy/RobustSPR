import SPR.N8.Chord44.Radicals
import SPR.N8.Chord44.LatePrice

/-!
# The price at the third true upper root

The strict bound on the width ratio forces pI > 1. Hence extending the
third-root bound to 1 keeps the sign in the quadratic difference.
-/

namespace SPR.N8.Chord44.Expanded

noncomputable section

variable (P : Expanded)

theorem DX : P.D * P.X < P.p * P.I := by
  apply lt_of_mul_lt_mul_right _ P.Yp.le
  rw [mul_assoc,P.Dxy]
  exact P.FK.trans (mul_lt_mul_of_pos_left P.KY (mul_pos P.pp P.Ip))

theorem pI : 1 < P.p * P.I :=
  P.R1.trans_lt (P.FK.trans (mul_lt_of_lt_one_right (mul_pos P.pp P.Ip)
    (P.KY.trans P.Y1)))

theorem pX : 1 < P.p * P.X :=
  P.pI.trans (mul_lt_mul_of_pos_left P.IX P.pp)

theorem p_inv : P.invA < P.p := P.l1.trans_lt P.p1

theorem IG : P.I < P.G := P.IX.trans (P.XK.trans P.KG)

/-- Extending the two-factor price to the right endpoint. -/
theorem right_price :
    (P.p - P.invA * P.G) * (P.G - P.I) < (P.p - P.invA) * (1 - P.I) := by
  have hx : 2-P.I < P.p := by
    apply lt_of_mul_lt_mul_left _ P.pp.le
    linarith only [P.pI,sq_nonneg (P.p-1)]
  have hy : 0 < P.p-P.invA-P.invA*(P.G-P.I) := by
    linarith only [hx,P.l1,P.G1,mul_le_of_le_one_left (sub_pos.mpr P.IG).le P.l1]
  linarith only [mul_pos (sub_pos.mpr P.G1) hy]

theorem cost_bound :
    (1 - P.invA) * P.v + (2 - P.invA) * P.w ≤
      (1 / P.G - P.invA) * (P.v + P.w / (1 - P.G)) := by
  have hg := P.Gp
  have hm := sub_pos.mpr P.G1
  rw [Layout.invA,P.A_eq,div_one]
  field_simp
  linarith only [mul_nonneg hm.le P.vp]

def cost := (P.θ^2-P.invA)*P.v+(2*P.θ^2-P.invA)*P.w

/-- Cost paid by the two inner roots of the lower quartic. -/
theorem cost_lt :
    P.cost < (P.p - P.invA) * (1 - P.I) * (1 - P.K) := by
  have he := P.θq_le.trans P.q1
  have ht := (div_lt_one P.Gp).mpr P.KG
  have hi : P.I < 1 := P.IX.trans P.X1
  have hc : P.K < P.K/P.G := (lt_div_iff₀ P.Gp).mpr
    (mul_lt_of_lt_one_right P.Kp P.G1)
  refine lt_of_le_of_lt ?_ (P.cost_bound.trans_lt (P.curved.trans
    ((mul_lt_mul_of_pos_right P.right_price (sub_pos.mpr ht)).trans
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hc 1)
      (mul_pos (sub_pos.mpr P.p_inv) (sub_pos.mpr hi))))))
  unfold cost
  linarith only [mul_nonneg (sub_nonneg.mpr he) (add_nonneg P.vp P.wp)]

end
end SPR.N8.Chord44.Expanded
