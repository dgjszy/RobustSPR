import SPR.N9.Late66.Top

/-!
# Saving the full pole gap in the chord estimate
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

open Twin66.Marked
variable (T : Marked L) (R : Roots P)
def gap := κ R - 1/(I.Z-L.v)

theorem loss_lt : R.loss < gap R := lt_sub_iff_add_lt.mpr R.apply_chord.toll
theorem gap_pos : 0 < gap R := R.chord.cost.trans (loss_lt R)
include T in
theorem gap_lt : gap R < 1 := by
  have hl := one_div_pos.mpr (sub_pos.mpr (L.vp.trans I.pZ))
  unfold gap
  exact (sub_lt_self _ hl).trans ((klt T R).trans (T.distances I).l1)

include T

theorem residual :
    R.price*(R.b-L.p) = R.F L.v*((I.Z-L.p)*(1-gap R)-gap R) := by
  have hu := T.unit
  have hb := sub_pos.mpr (L.vp.trans R.pb)
  have hz := sub_pos.mpr (L.vp.trans I.pZ)
  have he : (1-κ R)*(R.b-L.v) = R.b-L.p := by
    rw [κ,sub_mul,one_div_mul_cancel hb.ne']
    linarith only [hu]
  have hh : (I.Z-L.p)*(1-gap R)-gap R = (1-κ R)*(I.Z-L.v) := by
    rw [gap,show I.Z-L.p = I.Z-L.v-1 by linarith only [hu]]
    field_simp
    ring
  rw [←he,hh,mul_left_comm,R.apply_chord.touch.symm,mul_left_comm]

theorem carry :
    R.price*(R.b-L.p)*(1-gap R) ≤ R.F L.p*((I.Z-L.p)*(1-gap R)-gap R) := by
  have h := R.chord.right
  rw [T.unit,one_mul] at h
  have he := (le_div_iff₀ R.chord.vp).mp ((sub_le_sub_left (loss_lt R).le 1).trans h)
  have hp := pos_of_mul_pos_right
    ((mul_pos R.price_pos (sub_pos.mpr R.pb)).trans_eq (residual T R)) R.chord.vp.le
  rw [residual T R]
  linarith only [mul_le_mul_of_nonneg_right he hp.le]

theorem capital :
    P.k*((L.p-R.a)*(R.b-L.p))*(1-gap R) ≤
      (1+L.W.coeff 4)*(L.p-I.Ω)*(R.F L.p*((I.Z-L.p)*(1-gap R)-gap R)) := by
  have h₁ := mul_le_mul_of_nonneg_right R.endpoint (sub_nonneg.mpr R.pb.le)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (gap_lt T R).le)
  have h₃ := mul_le_mul_of_nonneg_left (carry T R) (mul_pos (Plot.ζp (L := L)) (sub_pos.mpr I.Ωp)).le
  linarith only [h₂,h₃]

end
end SPR.N9.Late66
