import SPR.N8.Upper566.Signs

/-!
# Physical factorizations for both sides of the comparison
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

open Five

omit V in
theorem quartic (a b c d : ℝ) : Form 4 1 (Lower44.quartic a b c d) := by
  have he : Lower44.quartic a b c d = fun t => (t-a)*(t-b)*(t-c)*(t-d) := by
    funext t
    unfold Lower44.quartic
    ring
  rw [he]
  simpa only [one_mul] using
    (((Form.linear a).mul (Form.linear b)).mul (Form.linear c)).mul (Form.linear d)

omit V in
theorem pair (L : Twin.Pair) : Form 2 1 L.val := by
  refine ⟨X^2-C (2*L.m)*X+C L.p, by compute_degree, ?_, ?_⟩
  · simp [coeff_X_pow]
  · simp [Twin.Pair.val, Twin.quad]

omit V in
theorem cubicWidth (R : Reading) : Form 4 0 R.width := by
  exact ((Form.poly R.ed).times R.e).raise (by decide)

omit V in
theorem shape (R : Reading) : Form 8 1 R.S := by
  have h := ((Form.linear R.a).mul (Form.linear R.b)).mul (Form.linear R.z)
  have hx : Form 4 1 R.X := quartic R.r R.s R.h R.l
  change Form 8 1 (fun t => R.S t)
  simpa only [one_mul, sub_zero, Reading.S, Frame.P, pow_two] using
    (((h.mul h).mul (pair R.L)).sub (hx.mul (cubicWidth R)))

theorem cut : ∃ W : ℝ → ℝ, Continuous W ∧ (∀ t, 0 < t → 0 ≤ W t) ∧
    (∀ t, R.z < t → 0 < W t) ∧ ∀ t, R.S t = ((t-R.τ)*(t-R.x))^2 * W t := by
  obtain ⟨P, hd, _, he⟩ := shape R
  have hp : Early.Ray P := by
    refine ⟨V.initial.trans_eq (he _), fun t ht => ?_⟩
    rw [← he]
    rcases ht.eq_or_lt with h | h
    · rw [← h]
      exact V.initial.le
    · exact V.lower _ h
  obtain ⟨W, hw⟩ := Head.extract hp hd R.tp
    (R.head.trans (R.ra.trans (R.ab.trans R.bx))) ((he _).symm.trans V.start)
    ((he _).symm.trans V.middle)
  have hf (t : ℝ) : R.S t = ((t-R.τ)*(t-R.x))^2 * W.eval t := by
    rw [he, hw.factor]
    ring
  refine ⟨_, W.continuous, fun t ht => hw.ray.nonneg _ ht.le, fun t ht => ?_, hf⟩
  exact pos_of_mul_pos_right ((V.late ht).trans_eq (hf _)) (sq_nonneg _)

end Reading.Valid

end
end SPR.N8.Upper566
