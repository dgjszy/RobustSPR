import SPR.N8.Boundary.Selection

/-!
# Physical axes at the limiting translation

The even width is still strictly positive at the translated origin.
The four upper-even roots are obtained from the stable unshifted
contraction at the limiting fraction. Only their distinctness and
nonvanishing complementary evaluations are needed here.
-/

namespace SPR.N8.Shift

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

private theorem upper_roots {J : Box 8} (hs : J.Stable) :
    ∃ x : Fin 4 → ℝ, StrictMono x ∧ ∀ i, 0 < x i ∧ (evenEnd J true).eval (x i) = 0 ∧
      ∀ v, (oddEnd J v).eval (x i) ≠ 0 := by
  let R := sourceRoots hs (parityCorner_mem J true true)
  let j (i : Fin 4) : Fin 7 := ⟨2*i.val, by omega⟩
  have he (i : Fin 4) : R.even i = bandPoint hs (j i) true := by
    rw [← sourcePhaseBands_same]
    fin_cases i <;> rfl
  refine ⟨R.even, R.even_order, fun i ↦ ⟨R.even_pos i, ?_⟩⟩
  have hj : (j i).val % 2 = 0 := by dsimp [j]; omega
  have hv (v : Bool) := bandPoint_values hs (j i) true v
  simp only [hj, ↓reduceIte] at hv
  rw [he]
  exact ⟨(hv true).1, fun v ↦ (hv v).2.ne_zero⟩

namespace Run

variable {K : Box 8} (u : Run K)

/-- The original first lower-even root. -/
abbrev α := firstEven u.base.stable

/-- Limiting lower even polynomial. -/
def A := even K u.α u.θ false

/-- Limiting upper even polynomial. -/
def F := even K u.α u.θ true

/-- One of the two limiting odd polynomials. -/
def H (v : Bool) := odd K u.α v

/-- Limiting even weak axis. -/
def P := evenAxis (numeratorPoly u.b)

/-- Limiting odd weak axis, before the physical factor X. -/
def Q := oddAxis (numeratorPoly u.b)

theorem factor : u.A = X * quotient u.base.stable := lower_factor _ _

theorem lower_zero : u.A.eval 0 = 0 := by rw [u.factor, eval_mul, eval_X, zero_mul]

theorem upper_eval (t : ℝ) :
    u.F.eval t = u.A.eval t + u.θ * (evenWidth K).eval (t + u.α) := by
  rw [F, A, even_upper, even_lower, eval_add, eval_mul, eval_C, taylor_eval, taylor_eval]

theorem upper_zero : 0 < u.F.eval 0 := by
  rw [u.upper_eval, u.lower_zero, zero_add, zero_add]
  exact mul_pos u.retained.1 (parity_widths_pos u.base.stable u.base.failed
    (firstEven_pos u.base.stable)).1

theorem odd_zero (v : Bool) : 0 < (u.H v).eval 0 := by
  have hv := bandPoint_values u.base.stable 0 false v
  rw [H, odd, taylor_eval, zero_add]
  exact (show (evenEnd K false).eval u.α = 0 ∧
    Signed false ((oddEnd K v).eval u.α) from hv).2

theorem unit_axes : ¬ (u.P = 0 ∧ u.Q = 0) := by
  rintro ⟨hp,hq⟩
  have hb := assemble_axes (numeratorPoly u.b)
  rw [show evenAxis (numeratorPoly u.b) = 0 from hp,
    show oddAxis (numeratorPoly u.b) = 0 from hq] at hb
  have hn : numeratorPoly u.b = 0 := by simpa [assemble] using hb.symm
  have hz : u.b = 0 := by
    funext i
    have h := coeff_numeratorPoly u.b i
    simpa [hn] using h.symm
  have h := u.unit
  simp [hz] at h

/-- Four distinct roots of the limiting upper quartic are away from zero,
the lower quartic and both odd cubics. -/
theorem separated_roots :
    ∃ x : Fin 4 → ℝ, StrictMono x ∧ ∀ i, u.F.eval (x i) = 0 ∧ x i ≠ 0 ∧
      u.A.eval (x i) ≠ 0 ∧ ∀ v, (u.H v).eval (x i) ≠ 0 := by
  let J := box K 0 u.θ le_rfl u.retained.1.le
  have hs : J.Stable := stable le_rfl u.retained.1.le u.base.stable u.base.failed
    (firstEven_pos u.base.stable) u.retained.2
  obtain ⟨x,hx,he⟩ := upper_roots hs
  refine ⟨fun i ↦ x i - u.α, fun i j h ↦ sub_lt_sub_right (hx h) _, ?_⟩
  intro i
  obtain ⟨hp,hf,ho⟩ := he i
  have hF : u.F.eval (x i - u.α) = 0 := by
    rw [evenEnd_box, even_upper, taylor_zero, taylor_zero, eval_add, eval_mul, eval_C] at hf
    rw [u.upper_eval, A, even_lower, taylor_eval, sub_add_cancel]
    exact hf
  refine ⟨hF, fun hz ↦ ?_, ?_, fun v ↦ ?_⟩
  · change x i - u.α = 0 at hz
    rw [hz] at hF
    exact u.upper_zero.ne' hF
  · rw [u.upper_eval, sub_add_cancel] at hF
    have hp' := mul_pos u.retained.1 (parity_widths_pos u.base.stable u.base.failed hp).1
    exact (show u.A.eval (x i - u.α) < 0 by linarith only [hF,hp']).ne
  · have hv := ho v
    rw [oddEnd_box, odd, taylor_zero] at hv
    rw [H, odd, taylor_eval, sub_add_cancel]
    exact hv

end Run
end
end SPR.N8.Shift
