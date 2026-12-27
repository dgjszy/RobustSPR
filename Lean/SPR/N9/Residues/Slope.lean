import SPR.N9.Residues.Positive

/-!
# First and third divided differences of proper pole terms
-/
namespace SPR.N9.Residues
noncomputable section

open Polynomial SPR.General.RadiusBound

variable {n : ℕ} {x : Fin n → ℝ} {L Q : ℝ[X]} {a b : ℝ}

theorem pole_deriv {t : ℝ} (r : ℝ) (h : a ≠ t) :
    HasDerivAt (fun z => r / (z - t)) (-r / (a - t) ^ 2) a := by
  convert! (hasDerivAt_const a r).div ((hasDerivAt_id a).sub_const t)
    (sub_ne_zero.mpr h) using 1
  simp

def slope (z : ℝ) (p : ℝ[X]) := p.derivative.eval z

theorem read_slope {r : Fin n → ℝ} (h : ∀ i, a ≠ x i)
    (he : frac L (nodeProduct x) =ᶠ[nhds a]
      (fun z => Q.eval z + ∑ i, r i / (z - x i))) :
    deriv (frac L (nodeProduct x)) a =
      slope a Q + ∑ i, -r i / (a - x i) ^ 2 := by
  have ht := (Q.hasDerivAt a).add (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => pole_deriv (r i) (h i)))
  exact (ht.congr_of_eventuallyEq he).deriv

/-- Divided difference [a,a,b,b], scaled by the positive cube of the length. -/
def third (a b : ℝ) (f : ℝ → ℝ) :=
  (b - a) * (deriv f a + deriv f b) - 2 * (f b - f a)

theorem quadratic (hq : Q.natDegree ≤ 2) :
    (b - a) * (slope a Q + slope b Q) - 2 * (Q.eval b - Q.eval a) = 0 := by
  have h : Q = C (Q.coeff 0) + C (Q.coeff 1) * X + C (Q.coeff 2) * X ^ 2 := by
    convert Q.as_sum_range_C_mul_X_pow' (n := 3) (Nat.lt_succ_of_le hq) using 1
    simp [Finset.sum_range_succ]
  rw [h]
  simp only [slope,sq,map_add,derivative_mul,derivative_C,derivative_X,
    eval_add,eval_mul,eval_X,eval_zero,eval_one,eval_C]
  ring

theorem third_pole {t r : ℝ} (ha : a ≠ t) (hb : b ≠ t) (h : a < b) (hp : 0 < r) :
    (b - a) * (-r / (a - t) ^ 2 + -r / (b - t) ^ 2) -
      2 * (r / (b - t) - r / (a - t)) < 0 := by
  have hu := sq_pos_of_ne_zero (sub_ne_zero.mpr ha)
  have hv := sq_pos_of_ne_zero (sub_ne_zero.mpr hb)
  apply lt_of_mul_lt_mul_right _ (mul_pos hu hv).le
  rw [zero_mul]
  have he := sub_ne_zero.mpr ha
  have hf := sub_ne_zero.mpr hb
  field_simp
  linarith only [mul_pos hp (pow_pos (sub_pos.mpr h) 3)]

end
end SPR.N9.Residues
