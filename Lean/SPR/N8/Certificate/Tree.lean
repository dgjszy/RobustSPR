import SPR.N8.Certificate.LogDerivative
import SPR.N8.Certificate.Pay

/-!
# A small kernel checker for sparse positivity

A tree designates the variable and normalization exponent at each
internal node. The children and the payments at the leaves are computed
from the input polynomial, rather than read from a coefficient file.
-/

namespace SPR.N8.Certificate.Sparse

/-- Internal nodes store i, m, the boundary subtree and the slope subtree. -/
inductive Tree
  | endPt
  | fork (i m : ℕ) (left right : Tree)

def check (n : ℕ) (p : Terms) : Tree → Bool
  | .endPt =>
    cover n (p.filter (fun a ↦ decide (0 ≤ a.2))) (p.filter (fun a ↦ decide (a.2 < 0)))
  | .fork i m a b => decide (i < n) && check n (face i p) a && check n (slope i m p) b

private theorem split_sum (n : ℕ) (x : ℕ → ℝ) (p : Terms) :
    value n x (p.filter (fun a ↦ decide (0 ≤ a.2))) +
      value n x (p.filter (fun a ↦ decide (a.2 < 0))) = value n x p := by
  induction p with
  | nil => simp [value]
  | cons a t ih =>
    obtain ⟨j,b⟩ := a
    rcases lt_or_ge b 0 with h|h
    · simp only [List.filter_cons,decide_eq_true_eq,if_pos h,if_neg h.not_ge,value]
      linarith only [ih]
    · simp only [List.filter_cons,decide_eq_true_eq,if_pos h,if_neg h.not_gt,value]
      linarith only [ih]

/-- All branches and terminal comparisons are verified in the kernel. -/
theorem sound {n : ℕ} {p : Terms} {t : Tree} (h : check n p t = true) : Valid n p := by
  induction t generalizing p with
  | endPt =>
    intro x hx
    rw [← split_sum]
    exact cover_nn hx h
  | fork i m a b l r =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact branch h.1.1 (l h.1.2) (r h.2)

end SPR.N8.Certificate.Sparse
