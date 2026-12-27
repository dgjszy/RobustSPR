import SPR.General.FixedFactor.Scale

/-!
# Exact finite-axis synthesis and the sign test

Compactification includes the nonzero coefficient at the new degree.
A technical row criterion is proved in both directions before doing
the interpolation. The weak numerator can have either endpoint missing.
-/

namespace SPR.General.FixedFactor

open Polynomial WideBoxes Regular Essential Set

noncomputable section

variable {n q : ℕ} {K : RawBox n} {a b g : ℝ[X]}

/-- Joint dependence on all coefficients of the factor, the member
and the compact squared-frequency parameter. -/
theorem continuous_product (n q : ℕ) :
    Continuous (fun p : RowSpace q × RowSpace n × ℝ ↦
      compactRow (n := n + q) (numeratorPoly p.1 * numeratorPoly p.2.1) p.2.2) := by
  let F (p : RowSpace q × RowSpace n × ℝ) :=
    vec (n + q) (numeratorPoly p.1 * numeratorPoly p.2.1)
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    simp only [F, vec, coeff_mul]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact ((RawBox.continuous_coeff _).comp continuous_fst).mul
      ((RawBox.continuous_coeff _).comp (continuous_fst.comp continuous_snd))
  have hd (p : RowSpace q × RowSpace n × ℝ) : numeratorPoly (F p) =
      numeratorPoly p.1 * numeratorPoly p.2.1 := by
    apply from_vec
    rw [Nat.add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_numeratorPoly_le _) (natDegree_numeratorPoly_le _))
  simpa only [Function.comp_def, hd] using (RawBox.continuous_row (n + q)).comp
    (hc.prodMk (continuous_snd.comp continuous_snd))

def tests (K : RawBox n) (g : ℝ[X]) : Set (RowSpace (n + g.natDegree)) :=
  (fun p : RowSpace n × ℝ ↦ compactRow (g * numeratorPoly p.1) p.2) ''
    (Icc K.lower K.upper ×ˢ Icc 0 1)

theorem compact (K : RawBox n) (g : ℝ[X]) : IsCompact (tests K g) := by
  apply (isCompact_Icc.prod isCompact_Icc).image
  simpa only [Function.comp_def, from_vec le_rfl] using!
    (continuous_product n g.natDegree).comp
      ((continuous_const (y := vec g.natDegree g)).prodMk (continuous_id (X := RowSpace n × ℝ)))

theorem row_mem (g : ℝ[X]) (ha : K.Contains a) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    compactRow (n := n + g.natDegree) (g * a) x ∈ tests K g := by
  refine ⟨(vec n a, x), ⟨⟨fun i ↦ (ha.2 i).1, fun i ↦ (ha.2 i).2⟩, hx⟩, ?_⟩
  simp only [from_vec ha.1.le]

/-- Full degrees and strict positivity at all finite frequencies also
give strict positivity on the compact row at infinity. -/
theorem compact_pos {a b : ℝ[X]} (ha : a.natDegree = n) (hb : b.natDegree = n)
    (hn : 0 < n) (hp : ∀ w, 0 < Segment.pairing a b w) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < rowDot (compactRow a x) (vec n b) := by
  let F (u : ℝ) := rowDot (compactRow a u) (vec n b)
  have hc : Continuous F := by unfold F rowDot compactRow; fun_prop
  have hm (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : 0 < F t := by
    obtain ⟨w, rfl⟩ := finite_compactification_surj ht.1 ht.2
    unfold F
    rw [rowDot_at_frequency ha.le, from_vec hb.le]
    exact div_pos (hp w) (by positivity)
  rcases hx.2.eq_or_lt with rfl | hu
  · have hnn : 0 ≤ F 1 := by
      have he : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]
        exact ⟨zero_le_one, le_rfl⟩
      exact (isClosed_le continuous_const hc).closure_subset
        (closure_mono (fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ (hm t ⟨ht.1.le, ht.2⟩).le) he)
    refine hnn.lt_of_ne fun h ↦ ?_
    unfold F at h
    rw [rowDot_compactRow_one ha.le] at h
    have h1 {p : ℝ[X]} (hd : p.natDegree = n) : p.coeff n ≠ 0 := by
      have hne : p ≠ 0 := ne_zero_of_natDegree_gt (hd ▸ hn)
      rw [← hd, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hne
    exact mul_ne_zero (h1 hb) (h1 ha) h.symm
  · exact hm _ ⟨hx.1, hu⟩

theorem row_criterion (hn : 0 < n) (hs : K.Stable) (hg : IsHurwitz g) :
    Solved K g ↔ ∃ v, ∀ r ∈ tests K g, 0 < rowDot r v := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨vec _ f, ?_⟩
    rintro _ ⟨⟨u, x⟩, ⟨hu, hx⟩, rfl⟩
    have ha := K.contains_polynomial u (fun i ↦ ⟨hu.1 i, hu.2 i⟩)
    exact compact_pos (degree ha hg) hf (by omega)
      ((Segment.frequencySPR_iff_pairing_pos
        (Polytope.hurwitz_mul (hs _ ha) hg)).mp (h _ ha)) x hx
  · rintro ⟨v, hv⟩
    have ha := K.corner_contains 0
    have ht := hv _ (row_mem g ha (x := 1) ⟨zero_le_one, le_rfl⟩)
    rw [rowDot_compactRow_one (degree ha hg).le] at ht
    refine ⟨_, polynomial_degree v (left_ne_zero_of_mul ht.ne'), fun a hm ↦ ?_⟩
    apply (Segment.frequencySPR_iff_pairing_pos
      (Polytope.hurwitz_mul (hs _ hm) hg)).mpr
    intro w
    have hp : 0 < 1 + w^2 := by positivity
    have hr := hv _ (row_mem g hm (x := w^2 / (1 + w^2))
      ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩)
    rw [rowDot_at_frequency (degree hm hg).le] at hr
    exact (div_pos_iff_of_pos_right (pow_pos hp _)).mp hr

/-- For a critical independent box a common stable factor of degree q
works exactly when a real polynomial of degree at most n+q-1 separates
the two signs of the original compact contacts. -/
theorem criterion (H : Weak K b) (hg : IsHurwitz g) :
    Solved K g ↔ Signs K b g.natDegree := by
  have hn := H.order
  rw [row_criterion (by omega) H.stable hg]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨compactScalarPolynomial _ (Loss.det (g * b) (numeratorPoly v)),
      compactScalarPolynomial_degree_le _ _, fun R ↦ ?_⟩
    rw [eval_compactScalarPolynomial, ← identity H hg R]
    exact hv _ (row_mem g R.mem R.unit)
  · rintro ⟨P, hd, hp⟩
    obtain ⟨f, hf, he⟩ := lift H hg
      (compactPullback_degree_le (n + g.natDegree - 1) P)
    let m := n + g.natDegree
    have ht (r) (hr : r ∈ tests K g) : 0 ≤ rowDot r (vec m (g * b)) ∧
        (rowDot r (vec m (g * b)) = 0 → 0 < rowDot r (vec m f)) := by
      obtain ⟨⟨u, x⟩, ⟨hu, hx⟩, rfl⟩ := hr
      have ha := K.contains_polynomial u (fun i ↦ ⟨hu.1 i, hu.2 i⟩)
      obtain ⟨c, hc, hr⟩ := rescale hg ha H.degree hx
      refine ⟨(mul_nonneg hc.le (nonnegative H ha hx)).trans_eq hr.symm, fun hz ↦ ?_⟩
      have ht' := (mul_eq_zero.mp (hr.symm.trans hz)).resolve_left hc.ne'
      obtain ⟨R, ha', hx'⟩ := node_of_zero H ha hx ht'
      change 0 < rowDot (compactRow (g * polynomial u) x) (vec (n + g.natDegree) f)
      change R.x = x at hx'
      rw [← ha', ← hx', identity H hg R, from_vec hf, he, compactScalarEval_pullback hd R.unit]
      exact hp R
    obtain ⟨_, _, hv⟩ := RawBox.correct_compact (compact K g) _ _ ht
    exact ⟨_, hv⟩

end

end SPR.General.FixedFactor
