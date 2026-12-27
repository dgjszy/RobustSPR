import SPR.N9.Hermite66.Quintic
import SPR.N9.Hermite66.Exterior

/-!
# The two spectra suffice without any additional choice of interpolant
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

def base := (X-C L.u)^2*(X-C L.v)^2
def upperSheet (q W : ℝ[X]) (l : ℝ) := L.base*q + (X-C L.h)*(X-C l)*W

theorem gap_eq (q W : ℝ[X]) (l : ℝ) :
    L.gap W (L.interpolant q) l =
      L.upperSheet q W l - L.base * L.line q * L.pair := by
  rw [gap,show X * (X-C L.u)^2 * (X-C L.v)^2 * L.interpolant q =
    L.base * (X*L.interpolant q) by unfold base; ring,L.decompose,rest,upperSheet]
  ring

theorem fits {q W : ℝ[X]} {l : ℝ} (hd : q.natDegree ≤ 5)
    (hm : (L.upperSheet q W l).eval L.m = 0)
    (hm' : (L.upperSheet q W l).derivative.eval L.m = 0)
    (hp : (L.upperSheet q W l).eval L.p = 0)
    (hp' : (L.upperSheet q W l).derivative.eval L.p = 0) :
    L.Fits W (L.interpolant q) l := by
  refine ⟨L.degree hd,?_,?_,?_,?_⟩ <;>
    rw [L.gap_eq] <;>
    simp only [pair,derivative_sub,derivative_mul,derivative_X_sub_C_sq,
      eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,hm,hm',hp,hp',sub_self,
      show (0:ℝ)^2 = 0 by norm_num,zero_mul,mul_zero,add_zero]

def bar (q : ℝ[X]) :=
  q.eval L.v/L.v - (L.m-L.v)^2*(L.p-L.v)^2*
    (q.coeff 5 + q.eval 0/(L.v*(L.m*L.p)^2))

theorem bar_eq (q : ℝ[X]) : L.bar q = (L.interpolant q).eval L.v := by
  have he := congrArg (eval L.v) (L.decompose q)
  simp only [rest,line,pair,eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_C] at he
  have hv := L.vpos
  unfold bar
  rw [div_mul_eq_div_div_swap]
  apply mul_left_cancel₀ hv.ne'
  rw [he]
  field_simp
  ring

end Window

end
end SPR.N9.Hermite66
