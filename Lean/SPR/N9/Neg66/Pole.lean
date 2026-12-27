import SPR.N9.Low66.Signs

/-!
# Price of a large physical origin
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

theorem dt_i {G : Gaps} (h : G.q+t G < 1) :
    G.i/(1-G.q)^2 < dt G := by
  have hp := sub_pos.mpr G.q1
  have hh : 0 < 1-G.q-t G := by linarith only [h]
  rw [dt_eq h,sq]
  exact (div_lt_div_of_pos_right (it G) (mul_pos hp hp)).trans
    (div_lt_div_of_pos_left (tp G) (mul_pos hp hh)
      (mul_lt_mul_of_pos_left (sub_lt_self _ (tp G)) hp))

include S hn

theorem i_low (hv : 1 ≤ G.V) : 2*G.a*G.q < 3*G.i := by
  have hw := omega S hn
  have h := Gaps.third_paid S.toCoeffs
  have hh := ex S.toCoeffs
  have he : G.B ≤ G.V^2*G.B :=
    le_mul_of_one_le_left G.Bp (one_le_pow₀ hv)
  have hr : G.R < G.a*G.q := mul_lt_mul_of_pos_left hw G.ap
  linarith only [h,hh,he,hr,G.yp,G.aq,mul_nonneg G.vp.le S.h₃]

theorem fee (hv : 1 ≤ G.V) : 1 < G.a*(1+G.q+G.q^2) := by
  have hw := omega S hn
  have h : G.ω+(1+G.q*G.ω)*G.V < (1+G.q+G.q^2)*G.V := by
    linarith only [mul_lt_mul_of_pos_right hw (mul_pos G.qp G.vp),
      le_mul_of_one_le_right G.qp.le hv,hw]
  apply lt_of_mul_lt_mul_right _ G.vp.le
  linarith only [cover S.toCoeffs,G.yp,mul_lt_mul_of_pos_left h G.ap]

theorem pole (hv : 1 ≤ G.V) : 12*G.q < 5 := by
  have hi := (it G).trans (Low66.short S (branch S hn))
  rw [budget,lt_div_iff₀ (add_pos one_pos G.qp)] at hi
  have ha : 2*G.a*(1+G.q) < 3*(1-G.q) := by
    apply lt_of_mul_lt_mul_left _ G.qp.le
    linarith only [hi,mul_lt_mul_of_pos_right (i_low S hn hv) (add_pos one_pos G.qp)]
  have h : 2*G.q+3*G.q^3 < 1 := by
    have hh : 0 < 1+G.q+G.q^2 := add_pos_of_pos_of_nonneg (add_pos one_pos G.qp) (sq_nonneg _)
    linarith only [mul_lt_mul_of_pos_right ha hh,
      mul_lt_mul_of_pos_left (fee S hn hv) (add_pos one_pos G.qp)]
  by_contra! hg
  linarith only [h,hg,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/12)
    (by linarith only [hg] : 5/12 ≤ G.q) 3]

end
end SPR.N9.Neg66
