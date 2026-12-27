import SPR.N9.Relocate.Short

/-!
# Replace two interpolation values by strict tests on the original corner
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

def adjust (t g e : ℝ) := C.strip *
  ((Polynomial.C t-X)*(Polynomial.C g*X+Polynomial.C e) -
    (X-Polynomial.C C.η)*(X-Polynomial.C C.O))

def trial (t g e : ℝ) := C.base + C.adjust t g e * C.sheet false true

theorem trial_degree (t g e : ℝ) : (C.trial t g e).natDegree ≤ 16 := by
  have hs : (C.sheet false true).natDegree ≤ 8 :=
    (natDegree_taylor _ _).trans_le (C.ok.sheet _ _).degree
  have hc : (C.adjust t g e).natDegree ≤ 8 := by
    unfold adjust strip
    compute_degree!
  exact natDegree_add_le_of_le C.baseDegree
    (natDegree_mul_le.trans (Nat.add_le_add hc hs))

theorem trial_read (t g e x : ℝ) :
    (C.trial t g e).eval x =
      C.strip.eval x * ((t-x)*(g*x+e)) * (C.sheet false true).eval x + C.second x := by
  simp only [trial,adjust,eval_add,eval_mul,eval_sub,eval_X,eval_C,C.base_read]
  ring

theorem kept {t g e x : ℝ} {s : Bool} (h : Signed s (C.base.eval x))
    (he : C.strip.eval x = 0 ∨ (C.sheet false true).eval x = 0) :
    Signed s ((C.trial t g e).eval x) := by
  rw [C.trial_read]
  rw [C.base_read] at h
  rcases he with he|he <;> simp only [he,zero_mul,mul_zero] at * <;> exact h

def entry (t g e : ℝ) := Gateway (C.trial t g e) true C.α (min C.r C.ρ) (max C.r C.ρ) C.ξ

/-- All three middle inequalities, before opening up the endpoints. -/
def acceptable (t g e : ℝ) : Prop :=
  (C.trial t g e).eval C.u < 0 ∧ (C.trial t g e).eval C.v < 0 ∧
    (C.trial t g e).eval C.y < 0

end Layout

end
end SPR.N9.Relocate
