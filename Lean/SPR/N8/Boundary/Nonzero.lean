import SPR.N8.Boundary.LimitAxes

/-!
# Nonvanishing of the limiting comparisons

At the four upper-even roots the second term detects the odd weak cubic.
Its vanishing forces the whole cubic to vanish. The remaining product then
detects the even weak axis. This argument makes no assumptions about how
many contacts have survived the limit.
-/

namespace SPR.N8.Shift.Run

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (u : Run K)

/-- Limiting T comparison for one odd endpoint. -/
def T (v : Bool) : ℝ[X] :=
  u.P * u.F * u.A + X * u.Q * u.H v * (u.F + u.A)

/-- Limiting symmetric L comparison. -/
def L : ℝ[X] :=
  u.P * u.F * u.A * (u.H true + u.H false) +
    X * u.Q * u.H true * u.H false * (u.F + u.A)

theorem lower_ne : u.A ≠ 0 := by
  intro h
  have hh : u.A.coeff 4 = 1 := even_top _ _ _ _
  simp [h] at hh

theorem upper_ne : u.F ≠ 0 := by
  intro h
  have hh := u.upper_zero
  simp [h] at hh

private theorem comparison_ne {U V : ℝ[X]} (hu : U ≠ 0)
    (hv : ∀ x, (∀ v, (u.H v).eval x ≠ 0) → V.eval x ≠ 0) :
    u.P * u.F * u.A * U + X * u.Q * V * (u.F + u.A) ≠ 0 := by
  intro h
  obtain ⟨x,hx,he⟩ := u.separated_roots
  have hq : u.Q = 0 := by
    have hd : u.Q.natDegree ≤ 3 := oddAxis_degree_le (natDegree_numeratorPoly_le u.b)
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx.injective ?_ ?_
    · intro i
      obtain ⟨hf,hi,ha,ho⟩ := he i
      have hh := congrArg (Polynomial.eval (x i)) h
      simp only [eval_add, eval_mul, eval_X, hf, mul_zero, zero_mul, zero_add, eval_zero] at hh
      by_contra hn
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hi hn) (hv _ ho)) ha) hh
    · rw [Fintype.card_fin]
      omega
  rw [hq, mul_zero, zero_mul, zero_mul, add_zero] at h
  exact u.unit_axes ⟨by
    by_contra hp
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hp u.upper_ne) u.lower_ne) hu) h, hq⟩

theorem T_ne (v : Bool) : u.T v ≠ 0 := by
  have h := u.comparison_ne (U := 1) (V := u.H v) one_ne_zero (fun _ hh ↦ hh v)
  rwa [mul_one] at h

theorem L_ne : u.L ≠ 0 := by
  have hs : u.H true + u.H false ≠ 0 := by
    intro hz
    have hh := add_pos (u.odd_zero true) (u.odd_zero false)
    rw [← eval_add, hz, eval_zero] at hh
    exact lt_irrefl _ hh
  have h := u.comparison_ne (V := u.H true * u.H false) hs (by
    intro x hx
    rw [eval_mul]
    exact mul_ne_zero (hx true) (hx false))
  rw [← mul_assoc (X * u.Q) (u.H true)] at h
  exact h

end
end SPR.N8.Shift.Run
