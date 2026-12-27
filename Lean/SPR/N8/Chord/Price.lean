import SPR.N8.Chord.Radicals
import SPR.N8.Chord.LatePrice

/-!
# The price at the third true upper root

The strict bound on the width ratio forces pI > 1. Hence extending the
third-root bound to 1 keeps the sign in the quadratic difference.
-/

namespace SPR.N8.Back.Expanded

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

theorem p_inv : P.invA < P.p := P.l1.trans P.p1

theorem IG : P.I < P.G := P.IX.trans (P.XK.trans P.KG)

/-- Extending the two-factor price to the right endpoint. -/
theorem right_price :
    (P.p - P.invA * P.G) * (P.G - P.I) < (P.p - P.invA) * (1 - P.I) := by
  have hx : 2-P.I < P.p := by
    apply lt_of_mul_lt_mul_left _ P.pp.le
    linarith only [P.pI,sq_nonneg (P.p-1)]
  have hy : 0 < P.p-P.invA-P.invA*(P.G-P.I) := by
    linarith only [hx,P.l1,P.G1,mul_lt_of_lt_one_left (sub_pos.mpr P.IG) P.l1]
  linarith only [mul_pos (sub_pos.mpr P.G1) hy]

theorem cost_bound :
    (1 - P.invA) * P.v + (2 - P.invA) * P.w ≤
      (1 / P.G - P.invA) * (P.v + P.w / (1 - P.G)) := by
  have hg := P.Gp
  have h : 1 < 1/P.G := (one_lt_div hg).mpr P.G1
  rw [mul_add,mul_div_left_comm]
  apply add_le_add (mul_le_mul_of_nonneg_right (by linarith only [h]) P.vp)
  rw [mul_comm P.w]
  apply mul_le_mul_of_nonneg_right _ P.wp
  rw [le_div_iff₀ (sub_pos.mpr P.G1),le_sub_iff_add_le,le_div_iff₀ hg]
  linarith only [sq_nonneg (1-P.G),mul_nonneg (sub_nonneg.mpr P.l1.le) (sq_nonneg P.G)]

/-- The common bound for the two highest width coefficients. -/
theorem price_bound :
    (1 - P.invA) * P.v + (2 - P.invA) * P.w <
      (P.p - P.invA) * (1 - P.D * P.X / P.p) * (1 - P.q) := by
  have hd := (div_lt_iff₀ P.pp).mpr (P.DX.trans_eq (mul_comm _ _))
  have h := sub_pos.mpr (P.l1.trans P.p1)
  have hc : P.q < P.K/P.G := (lt_div_iff₀ P.Gp).mpr P.qG
  refine P.cost_bound.trans_lt (P.curved.trans ?_)
  have ht := (div_lt_one P.Gp).mpr P.KG
  have hi : P.I < 1 := P.IX.trans P.X1
  refine lt_trans (mul_lt_mul_of_pos_right P.right_price (sub_pos.mpr ht)) ?_
  refine lt_trans (mul_lt_mul_of_pos_left (sub_lt_sub_left hc 1)
    (mul_pos h (sub_pos.mpr hi))) ?_
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left hd 1) h)
    (sub_pos.mpr P.q1)

def cost := (P.θ^2-P.invA)*P.v+(2*P.θ^2-P.invA)*P.w

theorem cost_lt :
    P.cost < (P.p - P.invA) * (1 - P.D * P.X / P.p) * (1 - P.θ ^ 2) := by
  have he := P.θq_le.trans P.q1.le
  have hd : P.D*P.X/P.p < 1 := (div_lt_one P.pp).mpr
    (P.DX.trans (mul_lt_of_lt_one_right P.pp (P.IX.trans P.X1)))
  apply lt_of_le_of_lt _ (P.price_bound.trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub_left P.θq_le 1) (mul_pos (sub_pos.mpr P.p_inv) (sub_pos.mpr hd)).le))
  unfold cost
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right he _) P.vp)
    (mul_le_mul_of_nonneg_right (sub_le_sub_right (by linarith only [he]) _) P.wp)

end
end SPR.N8.Back.Expanded
