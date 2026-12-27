import SPR.N9.Coupled.Three

/-!
# The changed quadratic and its six untouched factors
-/
namespace SPR.N9.Coupled
noncomputable section

open Polynomial Bands Ratio Shift

def part (a b c d : ℝ) : ℝ[X] := (X-C a)*(X-C b)*(X-C c)*(X-C d)

def jointFactor (k r π γ δ ξ β n w : ℝ) : ℝ[X] :=
  C k * (part r π γ δ * part ξ β n w)

theorem value (k r π γ δ ξ β n w t : ℝ) :
    (jointFactor k r π γ δ ξ β n w).eval t =
      ((t-r)*(t-w)) * (k*((t-π)*(t-γ)*(t-δ)*((t-ξ)*(t-β)*(t-n)))) := by
  simp only [jointFactor,part,eval_mul,eval_sub,eval_X,eval_C]
  ring

theorem middle {k a b c d e f t : ℝ} (hk : 0 < k)
    (ha : a < b) (_hb : b < c) (hd : d < e) (_he : e < f)
    (ht : b < t) (ht' : t < c) (hu : e < t) (hu' : t < f) :
    0 < k*((t-a)*(t-b)*(t-c)*((t-d)*(t-e)*(t-f))) :=
  mul_pos hk (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr (ha.trans ht)) (sub_pos.mpr ht)) (sub_neg.mpr ht'))
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (hd.trans hu)) (sub_pos.mpr hu))
      (sub_neg.mpr hu')))

theorem monoPart (a b c d : ℝ) : (part a b c d).Monic :=
  (((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c)).mul (monic_X_sub_C d)

@[simp] theorem degree (a b c d : ℝ) : (part a b c d).natDegree = 4 := by
  simp [part,natDegree_mul, X_sub_C_ne_zero]

theorem degree_bound (k r π γ δ ξ β n w : ℝ) :
    (jointFactor k r π γ δ ξ β n w).natDegree ≤ 8 := by
  apply le_trans (natDegree_C_mul_le _ _)
  simpa only [degree] using natDegree_mul_le (p := part r π γ δ) (q := part ξ β n w)

theorem top (k r π γ δ ξ β n w : ℝ) :
    (jointFactor k r π γ δ ξ β n w).coeff 8 = k := by
  rw [jointFactor,coeff_C_mul,show 8 = 4+4 from rfl,coeff_mul_add_eq_of_natDegree_le
    (degree _ _ _ _).le (degree _ _ _ _).le]
  have h (a b c d : ℝ) := (monoPart a b c d).coeff_natDegree
  simp only [degree] at h
  rw [h,h,one_mul,mul_one]

end
end SPR.N9.Coupled
