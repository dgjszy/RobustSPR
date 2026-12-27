import SPR.General.QuarticLift.Contact

/-!
# A strict opposite implication on the high frequency scale
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {A B P L U Z r T v R u : ℝ}

/-- At the limiting coefficient both extreme contacts factor exactly. -/
private theorem square (hz : Z = P * ((L + U) * r - 2 * L * U * v))
    (ht : T = P * (2 * r - (L + U) * v)) (u : ℝ) :
    face (P * L * U) L (P * (L + U)) P Z r T v u =
      P * (u - L) ^ 2 * (r - 2 * U * v + u * v) := by
  rw [hz, ht, face]
  ring

private theorem nonnegative (hu : L < U) (hp : 0 < P)
    (hb : L ≤ B) (hb' : B ≤ U) (hv : 0 < v) (hr : 2 * U * v < r)
    (hz : Z = P * ((L + U) * r - 2 * L * U * v)) (ht : T = P * (2 * r - (L + U) * v))
    (h : 0 ≤ u) :
    0 ≤ face (P * L * U) B (P * (L + U)) P Z r T v u := by
  have h₁ : 0 < r - 2 * U * v := sub_pos.mpr hr
  have h₂ : 0 < r - 2 * L * v := sub_pos.mpr (lt_trans
    (mul_lt_mul_of_pos_right (by linarith only [hu]) hv) hr)
  rcases le_total 0 (Z - u * T) with hh|hh
  · have h0 : 0 ≤ face (P * L * U) L (P * (L + U)) P Z r T v u := by
      rw [square hz ht]
      positivity
    unfold face at *
    linarith only [h0, mul_nonneg hh (sub_nonneg.mpr hb)]
  have h0 : 0 ≤ face (P * L * U) U (P * (L + U)) P Z r T v u := by
    rw [mul_right_comm P L U, add_comm L U,
      square (L := U) (U := L) (by rw [hz]; ring) (by rw [ht]; ring)]
    positivity
  unfold face at *
  linarith only [h0, mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hb')]

/-- Increasing R makes the two contacts strict. Beyond the point
where the even numerator changes sign both products are favorable. -/
theorem face_pos (hl : 0 < L) (hu : L < U) (hp : 0 < P)
    (ha : 0 < A) (ha' : A ≤ P * L * U) (hb : L ≤ B) (hb' : B ≤ U)
    (hv : 0 < v) (hr : 2 * U * v < r)
    (hz : Z = P * ((L + U) * r - 2 * L * U * v)) (ht : T = P * (2 * r - (L + U) * v))
    (hR : P * (L + U) < R) (hR' : R < 2 * P * U) (h : 0 ≤ u) :
    0 < face A B R P Z r T v u := by
  have hu' := hl.trans hu
  have hrr : 0 < r := lt_trans (by positivity) hr
  have hZ : P * U * r < Z := by
    rw [hz]
    linarith only [mul_pos (mul_pos hp hl) (sub_pos.mpr hr)]
  rcases h.eq_or_lt with h|h
  · subst u
    simp only [face, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
    have hb0 := hl.trans_le hb
    linarith only [mul_pos (sub_pos.mpr hZ) hb0,
      mul_nonneg (sub_nonneg.mpr hb) (mul_pos (mul_pos hp hu') hrr).le,
      mul_nonneg (sub_nonneg.mpr ha') hrr.le]
  rcases lt_or_ge (u * v) r with he|he
  · have hx := nonnegative hu hp hb hb' hv hr hz ht h.le
    have hy : 0 < P * L * U - A + (R - P * (L + U)) * u :=
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr ha') (mul_pos (sub_pos.mpr hR) h)
    unfold face at *
    linarith only [hx, mul_pos (sub_pos.mpr he) hy]
  have hlr := lt_of_mul_lt_mul_right (hr.trans_le he) hv.le
  have huu : U < u := by linarith only [hu', hlr]
  have hT : 0 < T := by
    rw [ht]
    apply mul_pos hp
    linarith only [hrr, hr, mul_lt_mul_of_pos_right hu hv]
  have hZT : Z < U * T := by
    rw [hz, ht]
    have hru : 0 < r - U * v := by linarith only [hr, hrr]
    linarith only [mul_pos (mul_pos hp (sub_pos.mpr hu)) hru]
  have hF : 0 < A - R * u + P * u ^ 2 := by
    have hpu := mul_lt_mul_of_pos_left hlr hp
    linarith only [ha, mul_pos (show 0 < P * u - R by linarith only [hpu, hR']) h]
  unfold face
  exact sub_pos.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hF.le)
    (mul_pos_of_neg_of_neg (sub_neg.mpr
      (hZT.trans (mul_lt_mul_of_pos_right huu hT))) (sub_neg.mpr (hb'.trans_lt huu))))

end
end SPR.General.QuarticLift
