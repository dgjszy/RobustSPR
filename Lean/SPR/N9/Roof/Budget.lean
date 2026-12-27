import SPR.N9.Roof.Jet

/-!
# Matching the two affine losses at the high pole
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

theorem loss :
    F.O * P.weight F 1 0 ≤ min 1 P.e * (2 * (F.f + F.h + F.k * (1 + F.u * F.v))) := by
  let c := F.f + F.h + F.k * (1+F.u * F.v)
  have h₁ := F.kp
  have h₂ := F.up
  have h₃ := F.vp
  have h₄ := F.fp
  have hc : F.s ≤ c := by
    unfold c
    linarith only [F.sh, h₄, show 0 < F.k*(1+F.u*F.v) by positivity]
  have hw := P.wp F
  have he := P.ep
  have hg := P.gp
  rcases le_total P.e 1 with ht|ht
  · rw [min_eq_right ht]
    have ho : F.O ≤ P.e^2 :=
      p.tolt.le.trans (P.sqe.symm.le.trans (mul_le_of_le_one_left (sq_nonneg _) P.gt.le))
    have hn : 0 ≤ 1 - P.e^2 := by nlinarith
    have hr := mul_le_of_le_one_left hn P.gt.le
    have hv : P.weight F 1 0 ≤ (2+(1-P.e^2))*c := by
      have hi : P.G-P.T ≤ 1-P.e^2 := by linarith only [hr,P.sqe]
      unfold c at *
      linarith only [p.lead,mul_le_mul_of_nonneg_left hi F.sp.le,mul_le_mul_of_nonneg_right hc hn]
    refine (mul_le_mul ho hv hw.le (sq_nonneg _)).trans ?_
    have hq : P.e*(2+(1-P.e^2)) ≤ 2 := by
      linarith only [mul_nonneg (sq_nonneg (1-P.e)) (show 0 ≤ 2+P.e by positivity)]
    change _ ≤ P.e*(2*c)
    linarith only [mul_le_mul_of_nonneg_right hq (mul_pos he (F.sp.trans_le hc)).le]
  · rw [min_eq_left ht,one_mul]
    have hu := mul_le_mul_of_nonneg_left (show 1 ≤ P.e^2 by nlinarith) hg.le
    refine (mul_le_of_le_one_left hw.le F.ot.le).trans ?_
    have hb : P.G-P.T ≤ 0 := by linarith only [P.sqe,hu]
    linarith only [p.lead,mul_nonpos_of_nonneg_of_nonpos F.sp.le hb]
end View
end
end SPR.N9.Roof

