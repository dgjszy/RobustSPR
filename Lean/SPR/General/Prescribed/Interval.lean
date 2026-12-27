import SPR.General.Prescribed.Criterion

/-!
# Interpolation in the real pole on one given box

A solution at r gives a strict test P = (r-X)f of degree n+2 with
negative top coefficient. At each positive x the sign of P(x) is
that of r-x. Positive linear combination therefore prescribes any
intermediate zero without changing the strict frequency inequalities.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Set

noncomputable section

variable {n : ℕ} {K : RawBox n} {p q f : ℝ[X]} {r x y : ℝ}

/-- The positive parameters of the working real factors. -/
def domain (K : RawBox n) : Set ℝ :=
  {r | 0 < r ∧ FixedFactor.Solved K (X + C r)}

/-- A test of degree n+2 before choosing the position of the pole. -/
structure Test (K : RawBox n) (p : ℝ[X]) : Prop where
  degree : p.natDegree ≤ n + 2
  top : p.coeff (n + 2) < 0
  pos : ∀ a, K.Contains a → ∀ w, 0 < Segment.pairing a p w

theorem factor_pair (a f : ℝ[X]) (r w : ℝ) :
    Segment.pairing a ((C r - X) * f) w = Segment.pairing ((X + C r) * a) f w := by
  simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
  ring

theorem Works.positive (hf : Works K r f) (hs : K.Stable) (hr : 0 < r) :
    f ≠ 0 ∧ ∀ j, 0 ≤ f.coeff j := by
  have ha := K.corner_contains 0
  have hg := factor_stable hr
  have he := FixedFactor.degree ha hg
  rw [natDegree_X_add_C] at he
  obtain ⟨hn, hp, _⟩ := proper
    (a := (X + C r) * K.corner 0)
    (by rw [leadingCoeff_mul, leadingCoeff_X_add_C, one_mul]; exact lead ha)
    (Polytope.hurwitz_mul (hs _ ha) hg) (hf.1.trans he.symm) (hf.2 _ ha)
  exact ⟨hn, hp⟩

theorem Works.test (hf : Works K r f) (hs : K.Stable) (hr : 0 < r) :
    Test K ((C r - X) * f) := by
  refine ⟨natDegree_mul_le.trans ?_, ?_, fun a ha w ↦ ?_⟩
  · rw [← neg_sub, natDegree_neg, natDegree_X_sub_C, hf.1]
    omega
  · obtain ⟨hn, hp⟩ := hf.positive hs hr
    rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (hf.1.trans_lt (Nat.lt_succ_self _)), mul_zero, zero_sub,
      neg_lt_zero, ← hf.1, coeff_natDegree]
    exact (hp _).lt_of_ne (leadingCoeff_ne_zero.mpr hn).symm
  · rw [factor_pair]
    exact (Segment.frequencySPR_iff_pairing_pos
      (Polytope.hurwitz_mul (hs _ ha) (factor_stable hr))).mp (hf.2 a ha) w

theorem Test.division (hp : Test K p) (hs : K.Stable) (hr : 0 < r) (hz : p.eval r = 0) :
    ∃ f, Works K r f ∧ (C r - X) * f = p := by
  have hd := hp.degree.antisymm (le_natDegree_of_ne_zero hp.top.ne)
  have hz' : (-p).IsRoot r := by simp [IsRoot, hz]
  obtain ⟨f, he⟩ := dvd_iff_isRoot.mpr hz'
  have hi : (C r - X) * f = p := by rw [← neg_sub, neg_mul, ← he, neg_neg]
  have hn : f ≠ 0 := by
    intro h
    have hh := hp.top
    simp [← hi, h] at hh
  rw [← hi, ← neg_sub, neg_mul, natDegree_neg, natDegree_mul (X_sub_C_ne_zero _) hn,
    natDegree_X_sub_C] at hd
  refine ⟨f, ⟨by omega, fun a ha ↦ ?_⟩, hi⟩
  apply (Segment.frequencySPR_iff_pairing_pos
    (Polytope.hurwitz_mul (hs _ ha) (factor_stable hr))).mpr
  intro w
  rw [← factor_pair, hi]
  exact hp.pos a ha w

theorem Test.at_root (hp : Test K p) (hs : K.Stable) (hr : 0 < r) (hz : p.eval r = 0) :
    r ∈ domain K := by
  obtain ⟨f, hf, _⟩ := hp.division hs hr hz
  exact ⟨hr, linear_iff.mpr ⟨_, hf⟩⟩

theorem Test.add (hp : Test K p) {c : ℝ} (hc : 0 ≤ c)
    (hd : q.natDegree ≤ n + 2) (ht : q.coeff (n + 2) ≤ 0)
    (hq : ∀ a, K.Contains a → ∀ w, 0 ≤ Segment.pairing a q w) :
    Test K (p + C c * q) := by
  refine ⟨natDegree_add_le .. |>.trans
    (max_le hp.degree ((natDegree_C_mul_le ..).trans hd)), ?_, fun a ha w ↦ ?_⟩
  · rw [coeff_add, coeff_C_mul]
    exact add_neg_of_neg_of_nonpos hp.top (mul_nonpos_of_nonneg_of_nonpos hc ht)
  · have he : Segment.pairing a (p + C c * q) w =
        Segment.pairing a p w + c * Segment.pairing a q w := by
      simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
      ring
    rw [he]
    exact add_pos_of_pos_of_nonneg (hp.pos a ha w) (mul_nonneg hc (hq _ ha _))

theorem Test.cross (hp : Test K p) (hs : K.Stable) (hr : 0 < r)
    (hd : q.natDegree ≤ n + 2) (ht : q.coeff (n + 2) ≤ 0)
    (hq : ∀ a, K.Contains a → ∀ w, 0 ≤ Segment.pairing a q w)
    (h₁ : p.eval r ≤ 0) (h₂ : 0 < q.eval r) : r ∈ domain K := by
  let c := -p.eval r / q.eval r
  have hc := div_nonneg (neg_nonneg.mpr h₁) h₂.le
  apply (hp.add hc hd ht hq).at_root hs hr
  rw [eval_add, eval_mul, eval_C, div_mul_cancel₀ _ h₂.ne', add_neg_cancel]

theorem interval (hs : K.Stable) : OrdConnected (domain K) := by
  constructor
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ r ⟨hl, hu⟩
  rcases hu.eq_or_lt with rfl | hu
  · exact ⟨hy, hy'⟩
  obtain ⟨f, hf⟩ := linear_iff.mp hx'
  obtain ⟨g, hg⟩ := linear_iff.mp hy'
  have H := hg.test hs hy
  have hr := hx.trans_le hl
  apply (hf.test hs hx).cross hs hr H.degree H.top.le (fun a ha w ↦ (H.pos a ha w).le)
  · obtain ⟨hn, hp⟩ := hf.positive hs hx
    rw [eval_mul, eval_sub, eval_C, eval_X]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (RawBox.positive_eval hn hp hr).le
  · obtain ⟨hn, hp⟩ := hg.positive hs hy
    rw [eval_mul, eval_sub, eval_C, eval_X]
    exact mul_pos (sub_pos.mpr hu) (RawBox.positive_eval hn hp hr)

end

end SPR.General.Prescribed
