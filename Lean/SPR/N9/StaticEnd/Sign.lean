import SPR.N9.Shift.Chords
import SPR.General.Loss.Before

/-!
# The determinant of an arbitrary test against a one-ended weak pair

This direction requires no first loss, weights or deformations. Even
non-strict readings at the nine positive marks will suffice.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial Bands Shift
variable {D : Data} {i : ℕ} {u : Bool}

def stage (i : ℕ) (u : Bool) := if u then i + 1 else i - 1

def side (i : ℕ) (u : Bool) (k : Fin 4) :=
  decide (level false k ≤ stage i u)

theorem factor (a : Pin D i u) (k : Fin 4) :
    Signed (side i u k) (a.t - D.z false (choice false i) k) := by
  unfold side
  by_cases e : level false k ≤ stage i u
  · rw [decide_eq_true e]
    exact sub_pos.mpr (a.after _ _ _ rfl e)
  rw [decide_eq_false e]
  exact sub_neg.mpr (a.before _ _ _ rfl (lt_of_not_ge e))

private theorem parity (i : ℕ) (u : Bool) (hi : 1 ≤ i) (hj : i ≤ 7) :
    (!(((((side i u 0 == side i u 1) == side i u 2) == side i u 3) ==
      (!(choice true i))))) = u := by
  interval_cases i <;> cases u <;> decide

theorem orientation (h : D.Valid) (a : Pin D i u) (hi : 1 ≤ i) (hj : i ≤ 7) :
    Signed u (-((D.A false (choice false i)).eval a.t * (D.P true).eval a.t)) := by
  have hs := (((factor a 0).mul (factor a 1)).mul (factor a 2)).mul (factor a 3)
  have he := ((hs.left (h.top false (choice false i))).mul (a.sign true)).neg
  rw [parity i u hi hj] at he
  rw [h.edge_eval]
  exact he

/-- The polynomial has degree at most eight. Its value at zero is negative
when the first component of the test has positive constant coefficient. -/
def det (D : Data) (E O : ℝ[X]) :=
  X * D.P false * O - D.P true * E

def accepts (D : Data) (E O : ℝ[X]) (i : ℕ) (t : ℝ) :=
  0 ≤ (D.A false (choice false i)).eval t * E.eval t +
    t * (D.A true (choice true i)).eval t * O.eval t

theorem read_sign (h : D.Valid) (a : Pin D i u) (hi : 1 ≤ i) (hj : i ≤ 7)
    {E O : ℝ[X]} (he : accepts D E O i a.t) :
    0 ≤ (if u then (1 : ℝ) else -1) * (det D E O).eval a.t := by
  let H := (D.A false (choice false i)).eval a.t
  let F := (D.A true (choice true i)).eval a.t
  let B := (D.P true).eval a.t
  have h₀ := a.balance_row _ _ rfl rfl
  simp only [eval_mul] at h₀
  have h₁ : H * (det D E O).eval a.t = -B * (H * E.eval a.t + a.t * F * O.eval a.t) := by
    simp only [det,eval_sub,eval_mul,eval_X,H,F,B]
    linear_combination a.t * O.eval a.t * h₀
  have h₂ : 0 ≤ -(H * B) * (det D E O).eval a.t := by
    rw [show -(H * B) * (det D E O).eval a.t =
      -B * (H * (det D E O).eval a.t) by ring, h₁, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) he
  have hs : Signed u (-(H * B)) := orientation h a hi hj
  cases u
  · rw [if_neg (by decide), neg_one_mul]
    exact neg_nonneg.mpr (nonpos_of_mul_nonneg_right h₂ (show -(H * B) < 0 from hs))
  rw [if_pos rfl, one_mul]
  exact nonneg_of_mul_nonneg_right h₂ (show 0 < -(H * B) from hs)

end
end SPR.N9.StaticEnd
