import SPR.N7.CubicWidthHermite
import Mathlib.LinearAlgebra.Lagrange

/-!
# Two interpolation signs at the third odd root

A cubic alternating on four nodes is positive beyond the last node.
A cubic with nonnegative top coefficient, zero at its first node and
nonpositive at two later nodes, stays nonpositive between those two.
Both statements follow from the same divided-difference identity.
-/

namespace SPR.N8.Third

open Polynomial

noncomputable section

variable {P : ℝ[X]} {a b u v z : ℝ}

private theorem second (hd : P.natDegree ≤ 3) (h : a < b) (h' : b < u) :
    ((P.eval u - P.eval b)/(u-b) - (P.eval b - P.eval a)/(b-a))/(u-a) =
      P.coeff 2 + P.coeff 3 * (a+b+u) := by
  rw [N7.eval_width_degree_three hd a,N7.eval_width_degree_three hd b,
    N7.eval_width_degree_three hd u]
  have h₁ := sub_pos.mpr h
  have h₂ := sub_pos.mpr h'
  have h₃ := sub_pos.mpr (h.trans h')
  field_simp
  ring

private theorem dip (hd : P.natDegree ≤ 3) (h : a < b) (h' : b < u)
    (ha : P.eval a ≤ 0) (hb : 0 < P.eval b) (hu : P.eval u ≤ 0) :
    P.coeff 2 + P.coeff 3 * (a+b+u) < 0 := by
  rw [← second hd h h']
  exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_trans
    (div_neg_of_neg_of_pos (sub_neg.mpr (hu.trans_lt hb)) (sub_pos.mpr h'))
    (div_pos (sub_pos.mpr (ha.trans_lt hb)) (sub_pos.mpr h)))) (sub_pos.mpr (h.trans h'))

private theorem rise (hd : P.natDegree ≤ 3) (h : a < b) (h' : b < u)
    (ha : 0 ≤ P.eval a) (hb : P.eval b ≤ 0) (hu : 0 < P.eval u) :
    0 < P.coeff 2 + P.coeff 3 * (a+b+u) := by
  rw [← second hd h h']
  exact div_pos (sub_pos.mpr (lt_of_le_of_lt
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb.trans ha)) (sub_pos.mpr h).le)
    (div_pos (sub_pos.mpr (hb.trans_lt hu)) (sub_pos.mpr h')))) (sub_pos.mpr (h.trans h'))

private theorem turn (hd : P.natDegree ≤ 3) (h : a < b) (h' : b < u) (h'' : u < v)
    (ha : 0 ≤ P.eval a) (hb : P.eval b ≤ 0) (hu : 0 < P.eval u) (hv : P.eval v ≤ 0) :
    P.coeff 3 < 0 := by
  apply neg_of_mul_neg_left _ (sub_pos.mpr (h.trans (h'.trans h''))).le
  linarith only [rise hd h h' ha hb hu,dip hd h' h'' hb hu hv]

theorem exterior (hd : P.natDegree ≤ 3) (h : a < b) (h' : b < u) (h'' : u < v)
    (hvz : v < z) (ha : P.eval a < 0) (hb : 0 < P.eval b)
    (hu : P.eval u < 0) (hv : 0 < P.eval v) : 0 < P.eval z := by
  by_contra! hz
  have h₁ := turn hd h' h'' hvz hb.le hu.le hv hz
  linarith only [dip hd h h' ha.le hb hu.le,rise hd h' h'' hb.le hu.le hv,
    mul_neg_of_neg_of_pos h₁ (sub_pos.mpr (h.trans (h'.trans h'')))]

theorem interior (hd : P.natDegree ≤ 3) (ht : 0 ≤ P.coeff 3) (h : a < b)
    (h' : b < u) (h'' : u < v) (ha : P.eval a = 0) (hb : P.eval b ≤ 0)
    (hv : P.eval v ≤ 0) : P.eval u ≤ 0 :=
  le_of_not_gt fun hu ↦ (turn hd h h' h'' ha.ge hb hu hv).not_ge ht

/-- A real quadratic interpolant at three ordered nodes, with no division
by any spectral value. -/
theorem three (h : a < b) (h' : b < u) (f : ℝ → ℝ) :
    ∃ T : ℝ[X], T.natDegree ≤ 2 ∧ T.eval a = f a ∧ T.eval b = f b ∧ T.eval u = f u := by
  let x : Fin 3 → ℝ := ![a,b,u]
  have hm : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact h
    · exact h'
  let T := Lagrange.interpolate Finset.univ x (f ∘ x)
  have he (i : Fin 3) : T.eval (x i) = f (x i) :=
    Lagrange.eval_interpolate_at_node (f ∘ x) hm.injective.injOn (Finset.mem_univ i)
  have hd : T.natDegree ≤ 2 := by
    apply natDegree_le_iff_degree_le.mpr
    simpa [T] using Lagrange.degree_interpolate_le (s := Finset.univ) (r := f ∘ x)
      hm.injective.injOn
  exact ⟨T,hd,he 0,he 1,he 2⟩

end
end SPR.N8.Third
