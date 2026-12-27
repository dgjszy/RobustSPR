import SPR.N9.TwoPrices.Read

/-!
# A product lower bound for two reciprocal gaps, without sorting the distant poles
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

/-- The price has one constant-distance term and two right-hand terms. -/
def charge (z p q : ℝ) := 3*z+p+2*q

structure Bill where
  a : ℝ
  b : ℝ
  c : ℝ
  z : ℝ
  p : ℝ
  q : ℝ
  zp : 0 < z
  pp : 0 < p
  qp : 0 < q
  za : z < a
  ab : a < b
  paid : 2 * charge z p q ≤ b
  cost : 2*a+2*b-a-p-2*q-4*z ≤ c

namespace Bill

variable (M N : Bill)

def excess := M.a-M.z
def bill := charge M.z M.p M.q

theorem ap : 0 < M.a := M.zp.trans M.za
theorem bp : 0 < M.b := M.ap.trans M.ab
theorem ep : 0 < M.excess := sub_pos.mpr M.za
theorem gp : 0 < M.bill := add_pos (add_pos (mul_pos (by norm_num) M.zp) M.pp)
  (mul_pos two_pos M.qp)

theorem floor : 3/2*M.b+M.excess ≤ M.c := by
  unfold excess
  have h := M.paid
  unfold charge at h
  linarith only [h,M.cost]

theorem total : 2*M.a*N.a+2*M.b*N.b+M.p*N.p+2*M.q*N.q+3*M.z*N.z < M.c*N.c := by
  have ha : 2*M.a*N.a ≤ 2*M.z*N.z+
      3/2*(M.b*N.excess+N.b*M.excess) := by
    have h₁ := mul_le_mul_of_nonneg_right
      (show M.a+M.z ≤ 3/2*M.b by
        have h := M.paid
        unfold charge at h
        linarith only [h,M.ab,M.pp,M.qp,M.zp]) N.ep.le
    have h₂ := mul_le_mul_of_nonneg_right
      (show N.a+N.z ≤ 3/2*N.b by
        have h := N.paid
        unfold charge at h
        linarith only [h,N.ab,N.pp,N.qp,N.zp]) M.ep.le
    unfold excess at *
    linarith only [h₁,h₂]
  have hb : 4*(M.p*N.p+2*M.q*N.q+5*M.z*N.z) ≤ M.b*N.b := by
    have h := mul_le_mul M.paid N.paid (mul_pos two_pos N.gp).le M.bp.le
    unfold charge at h
    linarith only [h,mul_pos M.zp N.zp,mul_pos M.zp N.pp,mul_pos M.zp N.qp,
      mul_pos M.pp N.zp,mul_pos M.pp N.qp,mul_pos M.qp N.zp,mul_pos M.qp N.pp,
      mul_pos M.qp N.qp]
  have hx (T : Bill) : 0 < 3/2*T.b+T.excess :=
    add_pos (mul_pos (by norm_num) T.bp) T.ep
  have hc := mul_le_mul M.floor N.floor (hx N).le ((hx M).trans_le M.floor).le
  linarith only [ha,hb,hc,mul_pos M.ep N.ep]

end Bill

end
end SPR.N9.TwoPrices
