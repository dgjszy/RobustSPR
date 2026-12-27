import SPR.N8.Price44.Moving

/-!
# One rational upper bound suffices for each terminal
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

omit C in
theorem translate (E : Inputs A) {z : ℝ} (hz : A.j ≤ z) (hz' : z ≤ 1) :
    9 * A.theta * (1 - 2 * A.t / 3) ^ 5 * (1 + 2 * A.d / (3 * A.m * A.F)) * (1 + z) ^ 2 <
      4 * z * A.left ^ 3 := by
  have he : A.j*(1+z)^2 ≤ z*(1+A.j)^2 := by
    have hf := mul_le_one₀ A.a1 (A.ap.le.trans hz) hz'
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hf)]
  have hk := E.cubic
  unfold Model.right at hk
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (1+A.j))
  linarith only [mul_lt_mul_of_pos_right hk (sq_pos_of_pos (add_pos zero_lt_one
    (A.ap.trans_le hz))),mul_le_mul_of_nonneg_right he (pow_pos E.sign 3).le]

omit C in
theorem leading (z s u : Fr) (h : (4 * z * s ^ 3 : Fr).valid u = true) : 0 < z.d := by
  have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  change 0 < (1*z.d*s.d^3)*u.d at hh
  by_contra! he
  simp [Nat.eq_zero_of_le_zero he] at hh

set_option maxHeartbeats 500000 in
-- Reusing the same rational endpoints under several integer powers.
theorem certified (E : Inputs A) {p : Fr} (hd : 0 < p.d) (h : cubic c p = true) : Hi p A.P := by
  refine (exactVal p hd).2.weaken A.pp.le (le_of_not_gt ?_)
  intro hp
  have hk := leading (hiJ c)
    (2+endJ c p-(1+endJ c p)*(2*p/3))
    (9*(theta c*(1-2*T c/3)^5*(1+2*d c/(3*M c*F c)))*(1+hiJ c)^2) h
  have he := translate E (above (jH C) hk) (jCap c hk)
  have h₀ := (l1.sub ((h2.mul (th C)).div l3 (by norm_num))
    (by linarith only [A.one])).pow 5
  have ht := l1.add ((l2.mul (dl C)).div ((h3.mul (mh C)).mul (fH C))
    (mul_pos (mul_pos (by norm_num) A.mp) A.fp))
  have hs := exactVal _ hk
  have h₁ := (l9.mul (((thetaL C).mul h₀).mul ht)).mul ((l1.add hs.1).pow 2)
  rw [mul_assoc (9:ℝ) A.theta,mul_assoc (9:ℝ)] at he
  exact he.not_ge (((h4.mul hs.2).mul ((top C E hd hp).pow 3)).check h₁ h)

end Test

end
end SPR.N8.Price44
