import SPR.General.Lift.Cancellation

/-!
# Every monic theorem of odd order implies the preceding raw even order

For odd degree both auxiliary polynomials are negative sufficiently
far along the negative real axis. The symmetric determinant is then
negative, whereas at zero it is positive. The root supplies a numerator
of exactly the original degree, with one common sign on the entire box.
-/

namespace SPR.General

open Polynomial WideBoxes Filter

/-- The universal raw statement includes an independent positive leading interval. -/
def V (n : ℕ) : Prop := ∀ K : RawBox n, K.Stable → K.Solved

namespace WideBoxes.RawBox

variable {n : ℕ}

private theorem negative_tail {q : ℝ[X]} (hq : Positive n q) (hn : Even n) :
    ∀ᶠ x : ℝ in atTop, q.eval (-x) < 0 := by
  let f := q.comp (-X)
  have hd : 0 < f.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    simp [f, natDegree_comp, hq.degree]
  have ho : Odd (n + 1) := hn.add_one
  have hl : f.leadingCoeff ≤ 0 := by
    rw [show f = q.comp (-X) from rfl, leadingCoeff_comp (by simp : (-X : ℝ[X]).natDegree ≠ 0),
      leadingCoeff_neg, leadingCoeff_X, hq.degree, ho.neg_one_pow]
    linarith [hq.top]
  simpa only [f, eval_comp, eval_neg, eval_X] using
    (f.tendsto_atBot_of_leadingCoeff_nonpos hd hl).eventually_lt_atBot 0

/-- Nonpositive determinant at any positive point suffices. This condition
is meaningful in both parities, with no restriction on the moving powers. -/
theorem symmetric_zero {p h : ℝ[X]} (hp : Positive n p) (hh : Positive n h)
    {x : ℝ} (hx : 0 < x)
    (ht : p.eval x * h.eval (-x) + p.eval (-x) * h.eval x ≤ 0) :
    ∃ r : ℝ, 0 < r ∧ p.eval r * h.eval (-r) + p.eval (-r) * h.eval r = 0 := by
  let f (r : ℝ) := p.eval r * h.eval (-r) + p.eval (-r) * h.eval r
  have hf : Continuous f :=
    (p.continuous.mul (h.continuous.comp continuous_neg)).add
      ((p.continuous.comp continuous_neg).mul h.continuous)
  have h0 : 0 < f 0 := by
    have ht := mul_pos hp.constant hh.constant
    simpa [f, coeff_zero_eq_eval_zero] using add_pos ht ht
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hx.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f x) (f 0) from ⟨ht, h0.le⟩)
  exact ⟨r, hr.1.lt_of_ne (by rintro rfl; exact h0.ne' he), he⟩

/-- At even order the two auxiliary directions need no compatibility constraint. -/
theorem solved_even_of_directions {K : RawBox n} (hs : K.Stable) (hn : Even n)
    {p h : ℝ[X]} (hp : Positive n p) (hh : Positive n h)
    (hpw : ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 → 0 < ratioRe (X * a) p w)
    (hhw : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a h w) : K.Solved := by
  obtain ⟨x, hx, hx₁, hx₂⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and ((negative_tail hp hn).and (negative_tail hh hn))).exists
  have he := add_neg (mul_neg_of_pos_of_neg (hp.real_pos x hx) hx₂)
    (mul_neg_of_neg_of_pos hx₁ (hh.real_pos x hx))
  obtain ⟨r, hr, hzero⟩ := symmetric_zero hp hh hx he.le
  exact solved_of_root hs hp hh hpw hhw hr hzero

theorem solved_even {K : RawBox n} (hs : K.Stable) (hn : Even n) (hm : P (n + 1)) :
    K.Solved := by
  by_contra hf
  obtain ⟨p, hp, hpw⟩ := strict_low hs hm hf
  obtain ⟨h, hh, hhw⟩ := strict_high hs hm hf
  exact hf (solved_even_of_directions hs hn hp hh hpw hhw)

end WideBoxes.RawBox

/-- The universal implication contains all degenerate boxes as well. -/
theorem raw_even_of_monic_succ {n : ℕ} (hn : Even n) (hp : P (n + 1)) : V n :=
  fun _ hs ↦ RawBox.solved_even hs hn hp

/-- Every raw theorem specializes to the monic theorem at the same degree. -/
theorem V.monic {n : ℕ} (h : V n) : P n := by
  intro K hs
  by_contra hf
  let S := Finset.univ.filter (fun i ↦ K.lower i < K.upper i)
  have hfail : FailsAt S := ⟨K, hs, fun i ↦ by simp [S], hf⟩
  obtain ⟨B, hb, _, hno⟩ := (failsAt_iff_fixed S).mp hfail
  exact hno (h B hb)

end SPR.General
