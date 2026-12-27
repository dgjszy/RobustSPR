import SPR.General.Witness.Opening
import SPR.General.Witness.Rational

/-!
# Strict certificates on the unmodified input box

A nonzero weak numerator of degree at most n has nonnegative coefficients.
Thus strict negative column sums detect absence of all weak directions,
even when the endpoints are irrational. Only the frequencies and weights
are replaced by rational numbers.
-/

namespace SPR.General.Witness

open Polynomial WideBoxes Set

variable {n k : ℕ} {K : RawBox n}

/-- A weak proper numerator is the limit of exact strict ones for a single
fixed source. This includes both a zero constant and a missing top degree. -/
private theorem nonneg_of_weak {p b : ℝ[X]} (hm : p.Monic) (hp : p.natDegree = n)
    (hs : IsHurwitz p) (hd : b.natDegree ≤ n) (hw : ∀ w, 0 ≤ ratioRe p b w)
    (j : ℕ) : 0 ≤ b.coeff j := by
  have htop := weak_top_nonneg hm hp hd (fun w _ ↦ hw w)
  have hcl : IsClosed {x : ℝ | 0 ≤ b.coeff j + x * p.coeff j} :=
    isClosed_le continuous_const (by fun_prop)
  have sub : Ioi (0 : ℝ) ⊆ {x : ℝ | 0 ≤ b.coeff j + x * p.coeff j} := by
    intro x hx
    change 0 < x at hx
    let c := b + C x * p
    have ht : 0 < c.coeff n := by
      have he : p.coeff n = 1 := by rw [← hp, coeff_natDegree, hm.leadingCoeff]
      simp only [c, coeff_add, coeff_C_mul, he, mul_one]
      exact add_pos_of_nonneg_of_pos htop hx
    have hc : c.natDegree = n :=
      ((natDegree_add_le ..).trans (max_le hd ((natDegree_C_mul_le ..).trans hp.le))).antisymm
        (le_natDegree_of_ne_zero ht.ne')
    have hc0 : c ≠ 0 := by
      intro he
      simp [he] at ht
    have hpos (w : ℝ) : 0 < ratioRe p c w := by
      have hv := Segment.value_ne_zero hs (z := axis w) (by simp [axis])
      have he : Segment.value c (axis w) =
          Segment.value b (axis w) + (x : ℂ) * Segment.value p (axis w) := by
        simp [c, Segment.value]
      change 0 < (Segment.value c (axis w) / Segment.value p (axis w)).re
      rw [he, add_div, mul_div_cancel_right₀ _ hv, Complex.add_re, Complex.ofReal_re]
      exact add_pos_of_nonneg_of_pos (hw w) hx
    simpa only [mem_setOf, c, coeff_add, coeff_C_mul] using
      Pole.coeff_nonneg hm hp hs hc hc0 hpos j
  have h := closure_minimal sub hcl
  rw [closure_Ioi] at h
  simpa using h (show (0 : ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl)

/-- Nonnegativity follows from any one actual source. -/
theorem weak_coefficients (hs : K.Stable) {b : ℝ[X]} (hd : b.natDegree ≤ n)
    (hw : ∀ a, K.Contains a → ∀ w, 0 ≤ Segment.pairing a b w) (j : ℕ) :
    0 ≤ b.coeff j := by
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  obtain ⟨p, hp, r, hr, he⟩ := K.projective_of_contains ha
  rw [he] at ha
  refine nonneg_of_weak hp.1 hp.2.1 (K.stable_iff_projective.mp hs _ hp) hd ?_ j
  intro w
  have h : 0 ≤ (Segment.value b (axis w) / Segment.value (C r * p) (axis w)).re := by
    unfold axis
    rw [Segment.real_ratio]
    exact div_nonneg (hw _ ha w) (Complex.normSq_nonneg _)
  simp only [Segment.value, eval₂_mul, eval₂_C, Complex.coe_algebraMap, mul_comm (r : ℂ),
    div_mul_eq_div_div, Complex.div_ofReal_re] at h
  simpa only [zero_mul] using! (le_div_iff₀ hr).mp h

/-- Strict column sums rule out even the zero-constant and lower-degree faces. -/
theorem Negative.tests {v : Fin k → Fin 4} {q : Fin k → ℚ} {w : Fin k → ℝ}
    (h : Negative K.lower K.upper v q w) (hw : ∀ i, 0 ≤ w i) (hs : K.Stable) :
    K.NegativeTests := by
  intro b hb hd
  by_contra! hno
  have hn := weak_coefficients hs hd hno
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), 0 < b.coeff j := by
    refine ⟨⟨b.natDegree, Nat.lt_succ_of_le hd⟩, ?_⟩
    exact (hn _).lt_of_ne (leadingCoeff_ne_zero.mpr hb).symm
  let A (i : Fin k) (j : Fin (n + 1)) := entry K.lower K.upper (v i) (q i) j
  have hlt : (∑ j : Fin (n + 1), b.coeff j * ∑ i, w i * A i j) < 0 := by
    apply Finset.sum_neg' (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hn _) (h j).le)
    exact ⟨j, Finset.mem_univ _, mul_neg_of_pos_of_neg hj (h j)⟩
  apply hlt.not_ge
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  have hh := hno _ (K.corner_contains (v i)) (q i)
  rw [pairing_eq_sum_moments _ _ hd] at hh
  have hsum := mul_nonneg (hw i) hh
  rw [Finset.mul_sum] at hsum
  refine hsum.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [mul_left_comm]
  rfl

/-- Certificate definition retains the exact endpoints of K. -/
def StrictObstruction (K : RawBox n) : Prop :=
  ∃ k : ℕ, k ≤ n + 1 ∧ ∃ (v : Fin k → Fin 4) (q w : Fin k → ℚ),
    (∀ i, 0 < q i) ∧ (∀ i, 0 < w i) ∧
      Negative K.lower K.upper v q (fun i ↦ w i)

/-- Only the weights are approximated here. -/
theorem strict_of_tests (h : K.NegativeTests) : StrictObstruction K := by
  obtain ⟨k, hk, v, q, w, hq, hw, hn⟩ := finite_tests h
  obtain ⟨δ, hd, hball⟩ := Metric.isOpen_iff.mp (open_columns v q) (K.lower, K.upper, w) hn
  choose r hrl hru using fun i ↦ exists_rat_btwn (lt_add_of_pos_right (w i) hd)
  have hpos (i) : 0 < (r i : ℝ) := (hw i).trans_lt (hrl i)
  refine ⟨k, hk, v, q, r, hq, (fun i ↦ by exact_mod_cast hpos i), ?_⟩
  apply hball (a := (K.lower, K.upper, fun i ↦ (r i : ℝ)))
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self, hd, true_and]
  refine (dist_pi_lt_iff hd).mpr ?_
  intro i
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hrl i))]
  exact sub_lt_iff_lt_add'.mpr (hru i)

/-- Equivalence on a single stable input, even with irrational frozen entries. -/
theorem strict_iff (hs : K.Stable) : K.NegativeTests ↔ StrictObstruction K := by
  refine ⟨strict_of_tests, ?_⟩
  rintro ⟨k, _, v, q, w, _, hw, hn⟩
  exact hn.tests (fun i ↦ by exact_mod_cast (hw i).le) hs

end SPR.General.Witness
