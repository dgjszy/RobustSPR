import SPR.General.Prescribed.Slope
import SPR.General.Prescribed.Orientation

/-!
# The lower moving power determines the residue sign

For adjacent moving powers j,j+1 on an unsolved stable box, every
admissible f for every feasible r satisfies (-1)^j f(-r) > 0. The
opposite weak inequality at any prescribed r is therefore equivalent
to synthesis in the original degree.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes

noncomputable section

variable {n j : ℕ} {K : RawBox n} {D : ℝ[X]} {r σ : ℝ}

/-- At a positive zero of an Euler direction, one can realize its sign
at the reflected point while preserving strictness at both ends. -/
theorem realize (hs : K.Stable) (h : Adjacent.Direction K D)
    (hr : r ∈ domain K) (hz : D.eval r = 0) (hp : 0 < σ * D.eval (-r)) :
    ∃ f, Works K r f ∧ 0 < σ * f.eval (-r) := by
  obtain ⟨h₀, hw⟩ := hr
  obtain ⟨f, hf⟩ := linear_iff.mp hw
  let p := (C r - X) * f
  let q := -(X * D)
  have hq : q.natDegree ≤ n + 1 := by
    rw [show q = -(X * D) from rfl, natDegree_neg]
    exact natDegree_mul_le.trans (by rw [natDegree_X]; have := h.degree; omega)
  have hn (a) (ha : K.Contains a) (w : ℝ) : 0 ≤ Segment.pairing a q w := by
    have he : Segment.pairing a q w = Segment.pairing (X * a) D w := by
      simp [q, Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
      ring
    rw [he]
    by_cases he : w = 0
    · simp [he, Segment.pairing, Segment.value]
    exact (h.positive a ha w (sq_pos_of_ne_zero he)).le
  have hs' : 0 < σ * q.eval (-r) := by
    simp only [q, eval_neg, eval_mul, eval_X, neg_mul, neg_neg, mul_left_comm σ r]
    exact mul_pos h₀ hp
  let c := (|σ * p.eval (-r)| + 1) / (σ * q.eval (-r))
  have hc : 0 < c := by unfold c; positivity
  have test := (hf.test hs h₀).add hc.le (hq.trans (Nat.le_succ _))
    (coeff_eq_zero_of_natDegree_lt (hq.trans_lt (Nat.lt_succ_self _))).le hn
  obtain ⟨g, hg, he⟩ := test.division hs h₀ (by simp [q, hz])
  refine ⟨g, hg, pos_of_mul_pos_right ?_ (show 0 ≤ 2 * r by positivity)⟩
  have ho := congrArg (eval (-r)) he
  change ((C r - X) * g).eval (-r) = (p + C c * q).eval (-r) at ho
  have hc' : (C c * q).eval (-r) = c * q.eval (-r) := by rw [eval_mul, eval_C]
  rw [eval_mul, eval_sub, eval_C, eval_X, eval_add, hc'] at ho
  have he' : c * (σ * q.eval (-r)) = |σ * p.eval (-r)| + 1 :=
    div_mul_cancel₀ _ hs'.ne'
  linarith only [congrArg (σ * ·) ho, he', neg_le_abs (σ * p.eval (-r))]

theorem mark (hs : K.Stable) (hk : ¬ K.Solved)
    (hm : ∃ r : ℝ, 0 < r ∧ ∃ g, Works K r g ∧ 0 < σ * g.eval (-r)) :
    ∀ s : ℝ, 0 < s → ∀ f, Works K s f → 0 < σ * f.eval (-s) := by
  obtain ⟨r, hr, g, hg, hp⟩ := hm
  intro s hs' f hf
  rcases orientation hs hk with h | h
  · exact mul_pos (pos_of_mul_pos_left hp (h _ hr _ hg).le) (h _ hs' _ hf)
  · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hp (h _ hr _ hg).le) (h _ hs' _ hf)

theorem adjacent_mark (hs : K.Stable) (hl : 1 ≤ j) (hu : j + 1 < n)
    (ha : ∀ i, (i : Fin (n + 1)).val ≠ j → i.val ≠ j + 1 → K.lower i = K.upper i) :
    ∃ r : ℝ, 0 < r ∧ ∃ f, Works K r f ∧ 0 < (-1 : ℝ)^j * f.eval (-r) := by
  let a := polynomial K.lower
  have hm : K.Contains a := K.contains_polynomial _ (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  obtain ⟨h₀, ht, hd⟩ := Adjacent.ends hl hu hm
  have hn : 2 ≤ n := by omega
  have H : Adjacent.Direction K (Adjacent.pencil a j) := by
    refine ⟨h₀, ht, hd, fun b hb w hw ↦ ?_⟩
    have h : Adjacent.pencil a j = Adjacent.pencil b j := by
      apply Adjacent.common
      intro i hi hi'
      by_cases hlt : i < n + 1
      · let k : Fin (n + 1) := ⟨i, hlt⟩
        have he := hb.2 k
        rw [← ha k hi hi'] at he
        exact (polynomial_coeff _ k).trans (le_antisymm he.1 he.2)
      · rw [coeff_eq_zero_of_natDegree_lt (hm.1.trans_lt (by omega : n < i)),
          coeff_eq_zero_of_natDegree_lt (hb.1.trans_lt (by omega : n < i))]
    rw [h]
    exact Adjacent.positive j hs hn hb hw
  obtain ⟨r, hr, hz⟩ := root H (by omega)
  exact ⟨r, hr, realize hs H (adaptive hs (by omega) H hr hz) hz (pencil_sign hs hn hm j hr hz)⟩

theorem zero (hr : 0 < r) (hk : K.Solved) :
    ∃ f, Works K r f ∧ f.eval (-r) = 0 := by
  obtain ⟨b, hd, hp⟩ := hk
  have hb : b ≠ 0 := by intro he; simpa [he, ratioRe] using hp _ (K.corner_contains 0) 0
  have hn := factor_stable hr
  refine ⟨(X + C r) * b, ⟨?_, fun a ha w ↦ ?_⟩, by simp⟩
  · rw [natDegree_mul (FixedFactor.nz hn) hb, hd, natDegree_X_add_C, Nat.add_comm]
  · have hv := Segment.value_ne_zero hn (z := axis w) (by simp [axis])
    change 0 < (Segment.value _ (axis w) / Segment.value _ (axis w)).re
    have hm (p : ℝ[X]) : Segment.value ((X + C r) * p) (axis w) =
        Segment.value (X + C r) (axis w) * Segment.value p (axis w) := eval₂_mul ..
    rw [hm, hm, mul_div_mul_left _ _ hv]
    exact hp a ha w

theorem parity_iff (hs : K.Stable) (hl : 1 ≤ j) (hu : j + 1 < n)
    (ha : ∀ i, (i : Fin (n + 1)).val ≠ j → i.val ≠ j + 1 → K.lower i = K.upper i)
    (hr : 0 < r) :
    K.Solved ↔ ∃ f, Works K r f ∧ (-1 : ℝ)^j * f.eval (-r) ≤ 0 := by
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := zero hr h
    exact ⟨f, hf, by rw [he, mul_zero]⟩
  · rintro ⟨f, hf, he⟩
    by_contra h
    exact he.not_gt (mark hs h (adjacent_mark hs hl hu ha) _ hr _ hf)

end

end SPR.General.Prescribed
