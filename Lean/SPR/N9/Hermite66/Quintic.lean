import SPR.N9.Hermite66.Identity

/-!
# Peeling the true leading and constant terms of the quintic
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

def line (q : ℝ[X]) := C (q.coeff 5)*X + C (q.eval 0/(L.m*L.p)^2)
def pair := (X-C L.m)^2*(X-C L.p)^2
def rest (q : ℝ[X]) := q - L.line q * L.pair
def interpolant (q : ℝ[X]) := (L.rest q).divX

theorem degree {q : ℝ[X]} (hq : q.natDegree ≤ 5) :
    (L.interpolant q).natDegree ≤ 3 := by
  have h₁ : (L.line q).natDegree ≤ 1 := by unfold line; compute_degree
  have h₂ : L.pair.natDegree ≤ 4 := by unfold pair; compute_degree
  have h₃ : (L.line q).coeff 1 = q.coeff 5 := by simp [line]
  have h₄ : L.pair.coeff 4 = 1 := by
    have hd (x : ℝ) : ((X-C x)^2).natDegree ≤ 2 := by compute_degree
    rw [pair,show 4 = 2+2 by rfl,coeff_mul_add_eq_of_natDegree_le (hd _) (hd _)]
    have he (x : ℝ) : ((X-C x)^2).coeff 2 = 1 := by simp [sq,sub_mul,mul_sub]
    rw [he,he,one_mul]
  have h₅ := (natDegree_sub_le q (L.line q * L.pair)).trans
    (max_le hq (natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)))
  rw [interpolant,natDegree_divX_eq_natDegree_tsub_one]
  suffices (L.rest q).natDegree ≤ 4 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases (show i = 5 ∨ 5 < i by omega) with rfl | h
  · rw [rest,coeff_sub,show 5 = 1+4 by rfl,coeff_mul_add_eq_of_natDegree_le h₁ h₂,h₃,h₄]
    simp
  exact coeff_eq_zero_of_natDegree_lt (h₅.trans_lt h)

theorem decompose (q : ℝ[X]) : X * L.interpolant q = L.rest q := by
  have hm := add_pos L.hpos L.ap
  have hp := add_pos L.hpos L.cpos
  have he : (L.rest q).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [rest,line,pair,eval_sub,eval_mul,eval_add,eval_pow,eval_C,eval_X,
      mul_zero,zero_add,zero_sub,neg_sq,mul_pow]
    rw [div_mul_cancel₀ _ (mul_pos (pow_pos hm 2) (pow_pos hp 2)).ne',sub_self]
  simpa only [he,map_zero,add_zero] using! X_mul_divX_add (L.rest q)

end Window

end
end SPR.N9.Hermite66
