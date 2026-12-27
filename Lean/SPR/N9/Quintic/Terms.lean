import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# The top two coefficients, including degree drops

The index names the second power. All rules are polynomial identities,
so neither of the two coefficients has to be nonzero.
-/

namespace SPR.N9.Quintic

open Polynomial

structure Terms (p : ℝ[X]) (m : ℕ) (a b : ℝ) : Prop where
  degree : p.natDegree ≤ m+1
  top : p.coeff (m+1) = a
  next : p.coeff m = b

namespace Terms

variable {p q : ℝ[X]} {m : ℕ} {a b u v : ℝ}

theorem line (x : ℝ) : Terms (X - C x) 0 1 (-x) := by
  refine ⟨by simp,by simp,by simp⟩

theorem times (h : Terms p m a b) (x : ℝ) :
    Terms (p * (X - C x)) (m+1) a (b-a*x) := by
  refine ⟨?_,?_,?_⟩
  · exact natDegree_mul_le.trans (Nat.add_le_add h.degree (natDegree_X_sub_C _).le)
  · rw [coeff_mul_X_sub_C,h.top,coeff_eq_zero_of_natDegree_lt
      (h.degree.trans_lt (Nat.lt_succ_self _)),zero_mul,sub_zero]
  rw [coeff_mul_X_sub_C,h.top,h.next]

theorem scale (h : Terms p m a b) (k : ℝ) :
    Terms (C k * p) m (k*a) (k*b) := by
  refine ⟨natDegree_mul_le.trans (by simpa using h.degree),?_,?_⟩
  · rw [coeff_C_mul,h.top]
  rw [coeff_C_mul,h.next]

theorem plus (h : Terms p m a b) (f : Terms q m u v) :
    Terms (p + q) m (a+u) (b+v) :=
  ⟨(natDegree_add_le p q).trans (max_le h.degree f.degree),by rw [coeff_add,h.top,f.top],
    by rw [coeff_add,h.next,f.next]⟩

theorem minus (h : Terms p m a b) (f : Terms q m u v) :
    Terms (p - q) m (a-u) (b-v) :=
  ⟨(natDegree_sub_le p q).trans (max_le h.degree f.degree),by rw [coeff_sub,h.top,f.top],
    by rw [coeff_sub,h.next,f.next]⟩

theorem below (h : Terms p m 0 b) : p.natDegree ≤ m := by
  have hd := h.degree
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases (show i = m+1 ∨ m+1 < i by omega) with rfl|h'
  · exact h.top
  exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt h')

theorem lower (hd : p.natDegree ≤ m) : Terms p m 0 (p.coeff m) :=
  ⟨hd.trans (Nat.le_succ _),coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _)),rfl⟩

theorem four (r s g j : ℝ) :
    Terms ((X - C r)*(X - C s)*(X - C g)*(X - C j)) 3 1 (-(r+s+g+j)) := by
  convert (((line r).times s).times g).times j using 1
  ring

end Terms
end SPR.N9.Quintic

