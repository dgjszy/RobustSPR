import SPR.N9.Relay.Scalar
import SPR.N9.Normal.Products

/-!
# A normalized reading and a first coefficient for a four-factor product
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial

def quad (a b c d : ℝ) : ℝ[X] := (X-C a)*(X-C b)*(X-C c)*(X-C d)

def slope (p : ℝ[X]) : ℝ := (derivative p).eval 0

variable (p q : ℝ[X])

theorem slope_eq : slope p = p.coeff 1 := by
  simp [slope,← coeff_zero_eq_eval_zero,coeff_derivative]

theorem slope_mul : slope (p*q) = slope p * q.eval 0 + p.eval 0 * slope q := by
  simp only [slope,derivative_mul,eval_add,eval_mul]

theorem slope_diff : slope (p-q) = slope p - slope q := by
  simp only [slope,map_sub,eval_sub]

theorem slope_X : slope X = 1 := by simp [slope]

variable {a b c d : ℝ}

theorem quad_zero : (quad a b c d).eval 0 = W a b c d := by
  simp only [quad,W,eval_sub,eval_mul,eval_X,eval_C,zero_sub,neg_mul,mul_neg,neg_neg]

theorem quad_eval (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    (quad a b c d).eval t = W a b c d * V (t/d) (t/c) (t/b) (t/a) := by
  simp only [quad,W,V,eval_sub,eval_mul,eval_X,eval_C]
  field_simp
  ring

theorem quad_slope (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (r : ℝ) :
    r * slope (quad a b c d) = -(W a b c d)*S (r/d) (r/c) (r/b) (r/a) := by
  simp only [slope,quad,W,S,derivative_mul,map_sub,derivative_X,derivative_C,
    eval_mul,eval_add,eval_sub,eval_one,eval_zero,eval_X,eval_C]
  field_simp
  ring

theorem quad_top (a b c d : ℝ) : (quad a b c d).coeff 4 = 1 :=
  (Quintic.Terms.four a b c d).top

end
end SPR.N9.Relay

