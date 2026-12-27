import SPR.N9.Single.Bound
import SPR.N9.TailQuad.Determinant

/-!
# The two leading coefficients of a real-valued product
-/
namespace SPR.N9.Twelve
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound

/-- Coefficients of order n and n-1, with the second one negated. -/
def Traced (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ n ∧ p.coeff n = a ∧ p.coeff (n-1) = -b ∧
    ∀ t, p.eval t = f t

namespace Traced

theorem root {f : ℝ → ℝ} {n : ℕ} {a b : ℝ} (h : Traced f (n + 1) a b) (z : ℝ) :
    Traced (fun t => f t*(t-z)) (n+2) a (b+a*z) := by
  obtain ⟨p,hd,ha,hb,hv⟩ := h
  refine ⟨p*(X-C z),natDegree_mul_le.trans
    (by rw [natDegree_X_sub_C]; omega),?_,?_,?_⟩
  · rw [mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C,ha,coeff_eq_zero_of_natDegree_lt
      (show p.natDegree < n+2 from Nat.lt_succ_of_le hd)]
    ring
  · change (p*(X-C z)).coeff (n + 1) = _
    change p.coeff n = -b at hb
    rw [mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C,hb,ha]
    ring
  · intro t
    rw [eval_mul,eval_sub,eval_X,eval_C,hv]

theorem line (z : ℝ) : Traced (fun t => t-z) 1 1 z :=
  ⟨X - C z, by simp, by simp, by simp, by simp⟩

theorem pair (L : Twin.Pair) : Traced L.val 2 1 (2*L.m) := by
  refine ⟨X^2-C (2*L.m)*X+C L.p, by compute_degree,?_,?_,?_⟩
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [Twin.Pair.val,Twin.quad]

theorem add {f g : ℝ → ℝ} {n : ℕ} {a b c : ℝ} (h : Traced f (n + 1) 1 a)
    (k : Traced g n 1 b) : Traced (fun t => f t + c*g t) (n + 1) 1 (a-c) := by
  obtain ⟨p,hd,ha,hb,hv⟩ := h
  obtain ⟨q,hq,hc,_,hw⟩ := k
  refine ⟨p+C c*q,(natDegree_add_le _ _).trans (max_le hd
    ((natDegree_C_mul_le _ _).trans (hq.trans (Nat.le_succ n)))),?_,?_,?_⟩
  · rw [coeff_add,coeff_C_mul,ha,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hq)]
    ring
  · change p.coeff n = -a at hb
    change (p+C c*q).coeff n = _
    rw [coeff_add,coeff_C_mul,hb,hc]
    ring
  · simp [hv,hw]

end Traced

end
end SPR.N9.Twelve
