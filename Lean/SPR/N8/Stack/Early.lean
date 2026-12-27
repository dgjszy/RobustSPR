import SPR.N8.Stack.Gain

/-!
# A short bound for the early factor

The strong secant already bounds its value at the first odd root.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

variable (hm : A.b < P.R.m)
include hm

theorem quick :
    P.L.val A.a * (A.d - A.a) ^ 2 < P.L.val A.b * (A.d - A.b) ^ 2 := by
  have h₁ := sub_pos.mpr A.au
  have h₂ := sub_pos.mpr A.bd
  have h₃ := sub_pos.mpr (A.au.trans A.ud)
  have h := P.value_rise hm
  unfold g at h
  have ha := A.ap
  have hb := A.bp
  field_simp at h
  have he : P.L.val A.a*((A.u-A.a)*(A.d-A.a)) <
      P.L.val A.b*((A.u-A.b)*(A.d-A.b)) := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [h,mul_pos (sub_pos.mpr A.ab)
      (mul_pos P.pb.1 (mul_pos (sub_pos.mpr A.bu) h₂))]
  apply lt_of_mul_lt_mul_left _ h₁.le
  linarith only [mul_lt_mul_of_pos_right he h₃,mul_pos (mul_pos P.pb.1 h₂)
    (mul_pos (sub_pos.mpr A.ab) (sub_pos.mpr A.ud))]

theorem short (hs : 0 ≤ P.L.m) : P.L.val A.a < (A.d - A.b) ^ 2 := by
  by_contra! hf
  let q := Real.sqrt (P.L.val A.a)
  have hq : q^2 = P.L.val A.a := Real.sq_sqrt P.pa.1.le
  have hu : A.d-A.b ≤ q := by nlinarith only [hf,hq,show 0 ≤ q from Real.sqrt_nonneg _]
  have hv : A.a-P.L.m ≤ q := by
    nlinarith only [hq,P.L.lower hs A.a,show 0 ≤ q from Real.sqrt_nonneg _]
  have hb : P.L.val A.b ≤ (q+(A.b-A.a))^2 := by
    linarith only [hq,P.L.delta A.a A.b,
      mul_le_mul_of_nonneg_right hv (sub_pos.mpr A.ab).le]
  have ht : (q+(A.b-A.a))*(A.d-A.b) ≤ q*(A.d-A.a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_pos.mpr A.ab).le]
  have hp := add_pos ((sub_pos.mpr A.bd).trans_le hu) (sub_pos.mpr A.ab)
  apply (P.quick hm).not_ge
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
  rw [← mul_pow,← hq,← mul_pow]
  exact pow_le_pow_left₀ (mul_pos hp (sub_pos.mpr A.bd)).le ht 2

end Slice

end
end SPR.N8.Stack
