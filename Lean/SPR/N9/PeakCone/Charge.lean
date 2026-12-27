import SPR.N9.PeakCone.Gain

/-!
# First-order cost and comparison with the distant root
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Peak
variable (P : Peak)

theorem charge (h : P.AtPeak) :
    P.a^2*(P.g+P.l+1-P.a) < (P.g-2*P.a)*total 4 P.a P.e P.l := by
  have hp : 0 < P.g+P.l+1-P.a := by linarith [P.g0,P.ep,P.lp]
  have hv := P.total_pos h
  refine lt_trans (mul_lt_mul_of_pos_right (P.U0.trans_le (P.paid h)) hp) ?_
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (P.head_cost h) hv)
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc,mul_assoc (P.r i) (P.head i)]
  apply mul_le_mul_of_nonneg_left _ (P.r0 i)
  rcases le_or_gt (P.T i (P.l-P.δ)) 0 with ht | ht
  · exact (mul_nonpos_of_nonpos_of_nonneg ht hp.le).trans (mul_pos (P.head_pos i) hv).le
  obtain ⟨hu,hd⟩ := P.expenses ht
  rw [_root_.mul_comm (P.head i)]
  exact mul_le_mul hu (by unfold head; linarith) hp.le hv.le

theorem more (h : P.AtPeak) : P.a^2 < total 4 P.a P.e P.l := by
  by_contra! hh
  have hg : 0 < P.g-2*P.a := (Finset.sum_nonneg fun i _ => mul_nonneg (P.r0 i)
    (P.head_pos i).le).trans_lt (P.head_cost h)
  linarith only [P.charge h,mul_le_mul_of_nonneg_left hh hg.le,
    mul_nonneg (sq_nonneg P.a) (by linarith [P.lp,P.ap] : 0 ≤ P.a+1+P.l)]

def J := (P.p+P.l)^2-3*(P.p-1)^2

theorem root_cost (h : P.AtPeak) :
    (P.g-P.p)*(P.g+P.l)^2 > (P.g-1)^3 := by
  have w := P.bounds h
  have hp : P.p < 5 := by unfold p; linarith [w.high,w.cap]
  have hj : 0 < P.J := by
    have ht := P.p1
    have := w.gain
    unfold J
    nlinarith [w.gain,mul_pos (by linarith : 0 < P.p) (by linarith : 0 < 5-P.p),
      mul_pos (by linarith : 0 < P.l-2) (by linarith : 0 < 2*P.p+P.l+2)]
  have hc := PeakCone.charge P.a1.le w.cap w.low w.high w.gain.le
  let z := total 4 P.a P.e P.l
  let d := P.a^2*(P.l+1+P.e)+(P.a-P.e)*z
  have hd : d < (P.g-P.p)*(z-P.a^2) := by
    unfold p d z; linarith only [P.charge h]
  have hx : (z-P.a^2)*(P.p-1)^3 ≤ d*P.J := by
    simp only [cost,N,Nat.cast_ofNat,Nat.cast_one] at hc
    exact sub_nonneg.mp hc
  have hh := hx.trans_lt (mul_lt_mul_of_pos_right hd hj)
  have h1 : (P.p-1)^3 < (P.g-P.p)*P.J := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (P.more h)).le
    change (z-P.a^2)*_ < (z-P.a^2)*_
    linarith only [hh]
  have hz : 0 < (2*P.l+3-P.p)*(P.g-P.p)^2 := mul_pos (by linarith [w.gain])
    (sq_pos_of_pos (sub_pos.mpr P.g0))
  unfold J at h1
  linarith only [h1,hz]

end Peak

end
end SPR.N9.PeakCone
