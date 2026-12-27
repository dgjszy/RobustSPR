import SPR.General.Essential.Rank
import SPR.General.Loss.Support

/-!
# Contact nodes, including the two compactification ends

The scalar representation has the actual leading coefficient of the
denominator at the right endpoint. Coincident interior contacts have
identical denominators, also for a moving leading term.
-/

namespace SPR.General.Essential

open Polynomial Set WideBoxes Regular RadiusBound

noncomputable section

variable {n : ℕ} {K : RawBox n} {b a : ℝ[X]} {x : ℝ}

/-- A compact test row on which the weak reference vanishes. -/
structure Node (K : RawBox n) (b : ℝ[X]) where
  den : ℝ[X]
  x : ℝ
  l : ℝ
  mem : K.Contains den
  unit : x ∈ Icc 0 1
  zero : rowDot (compactRow den x) (vec n b) = 0
  ne : l ≠ 0
  first : x = 0 → l < 0
  last : x = 1 → 0 < l
  eval : ∀ v : RowSpace n, rowDot (compactRow den x) v =
    l * compactScalarEval (n - 1) (Loss.det b (numeratorPoly v)) x

theorem node_of_zero (H : Weak K b) (ha : K.Contains a) (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : rowDot (compactRow a x) (vec n b) = 0) :
    ∃ R : Node K b, R.den = a ∧ R.x = x := by
  have hn := H.order
  rcases hx.1.eq_or_lt with h | hl
  · subst x
    have hb : b.coeff 0 = 0 := by
      rw [rowDot_compactRow_zero] at hz
      exact (mul_eq_zero.mp hz).resolve_right (K.coeff_pos ha 0).ne'
    have hp := inner H (j := 1) (by decide) (by omega)
    have h₀ : 0 < a.coeff 0 := K.coeff_pos ha 0
    have hl := div_neg_of_neg_of_pos (neg_neg_of_pos h₀) hp
    refine ⟨⟨a, 0, -a.coeff 0 / b.coeff 1, ha, hx, hz, hl.ne, fun _ ↦ hl, by simp, ?_⟩,
      rfl, rfl⟩
    intro v
    rw [rowDot_compactRow_zero, compactScalarEval_zero, Loss.det_constant, hb, zero_mul, zero_sub]
    have he : (numeratorPoly v).coeff 0 = v 0 := coeff_numeratorPoly v 0
    rw [he]
    field_simp
  rcases hx.2.eq_or_lt with h | hu
  · subst x
    have hb : b.coeff n = 0 := by
      rw [rowDot_compactRow_one ha.1.le] at hz
      exact (mul_eq_zero.mp hz).resolve_right (K.coeff_pos ha (Fin.last n)).ne'
    have hp := inner H (j := n - 1) (by omega) le_rfl
    have h₁ : 0 < a.coeff n := K.coeff_pos ha (Fin.last n)
    have hh := div_pos h₁ hp
    refine ⟨⟨a, 1, a.coeff n / b.coeff (n - 1), ha, hx, hz, hh.ne', by simp,
      fun _ ↦ hh, ?_⟩, rfl, rfl⟩
    intro v
    rw [rowDot_compactRow_one ha.1.le, compactScalarEval_one,
      Loss.det_top (by omega) H.degree (natDegree_numeratorPoly_le _), hb, zero_mul, sub_zero]
    have he : (numeratorPoly v).coeff n = v (Fin.last n) := coeff_numeratorPoly v (Fin.last n)
    rw [he]
    field_simp
  · obtain ⟨w, hw, he⟩ := Loss.positive_frequency ⟨hl, hu⟩
    have hp := hz
    rw [← he, rowDot_at_frequency ha.1.le, from_vec H.degree] at hp
    obtain ⟨l, hr⟩ := H.contact ha hw ((div_eq_zero_iff.mp hp).resolve_right (by positivity))
    exact ⟨⟨a, x, x * l, ha, hx, hz, mul_ne_zero hl.ne' hr.height, fun h ↦ (hl.ne' h).elim,
      fun h ↦ (hu.ne h).elim, Loss.height_scalar (by omega) ha.1.le H.degree he hr.even hr.odd⟩,
      rfl, rfl⟩

namespace Node

def row (R : Node K b) : RowSpace n := compactRow R.den R.x

theorem physical (R : Node K b) (H : Weak K b) {w : ℝ} (hw : w ^ 2 / (1 + w ^ 2) = R.x) :
    Segment.pairing R.den b w = 0 := by
  have h := R.zero
  rw [← hw, rowDot_at_frequency R.mem.1.le, from_vec H.degree] at h
  exact (div_eq_zero_iff.mp h).resolve_right (by positivity)

/-- A positive interior contact fixes the entire physical denominator. -/
theorem same_den (R S : Node K b) (H : Weak K b) (hi : R.x ∈ Ioo 0 1)
    (he : R.x = S.x) : R.den = S.den := by
  obtain ⟨w, hw, hu⟩ := Loss.positive_frequency hi
  have hz := R.physical H hu
  have hz' := S.physical H (hu.trans he)
  have hh := H.axes R.mem hw hz
  ext j
  by_cases hj : j ≤ n
  · let i : Fin (n + 1) := ⟨j, by omega⟩
    have hr := RawBox.extreme_at_contact H.pair R.mem hw.ne' hz i
    have hs := RawBox.extreme_at_contact H.pair S.mem hw.ne' hz' i
    let z := if i.val % 2 = 0 then (evenAxis b).eval (w^2) else w^2 * (oddAxis b).eval (w^2)
    have hn : z ≠ 0 := by
      unfold z
      split
      · exact hh.1
      · exact mul_ne_zero (pow_ne_zero _ hw.ne') hh.2
    rcases lt_or_gt_of_ne (mul_ne_zero (pow_ne_zero (i.val / 2)
      (by norm_num : (-1 : ℝ) ≠ 0)) hn) with h | h
    · exact (hr.2 h).trans (hs.2 h).symm
    · exact (hr.1 h).trans (hs.1 h).symm
  · rw [coeff_eq_zero_of_natDegree_lt (R.mem.1.trans_lt (lt_of_not_ge hj)),
      coeff_eq_zero_of_natDegree_lt (S.mem.1.trans_lt (lt_of_not_ge hj))]

theorem reproduce (H : Weak K b) {P : ℝ[X]} (hd : P.natDegree ≤ n - 1) :
    ∃ v : RowSpace n, ∀ R : Node K b, rowDot R.row v = R.l * P.eval R.x := by
  obtain ⟨f, hf, he⟩ := lift H (compactPullback_degree_le (n - 1) P)
  refine ⟨vec n f, fun R ↦ ?_⟩
  rw [row, R.eval, from_vec hf, he, compactScalarEval_pullback hd R.unit]

theorem same_sign (R S : Node K b) (H : Weak K b) (he : R.x = S.x) : 0 < R.l * S.l := by
  rcases R.unit.1.eq_or_lt with h | hl
  · exact mul_pos_of_neg_of_neg (R.first h.symm) (S.first (h.trans he).symm)
  rcases R.unit.2.eq_or_lt with h | hu
  · exact mul_pos (R.last h) (S.last (he.symm.trans h))
  have hr : R.row = S.row := by rw [row, row, R.same_den S H ⟨hl, hu⟩ he, he]
  obtain ⟨v, hv⟩ := reproduce H (P := 1) (by simp)
  have hh := congrArg (fun r ↦ rowDot r v) hr
  simp only [hv, eval_one, mul_one] at hh
  rw [hh]
  exact mul_self_pos.mpr S.ne

end Node
end

end SPR.General.Essential
