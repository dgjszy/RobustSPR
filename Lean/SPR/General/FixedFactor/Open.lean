import SPR.General.FixedFactor.Moments
import SPR.General.Essential.Two

/-!
# Joint openness for prescribed factors and rational numerators

Parameterize the original independent box by a closed unit cube. This
works continuously even at zero widths. All strict estimates include
the top frequency and therefore enforce the actual numerator degree.
-/

namespace SPR.General.FixedFactor

open Polynomial Set WideBoxes Essential

noncomputable section

abbrev Bounds (n : ℕ) := RowSpace n × RowSpace n
abbrev Coeffs (m : ℕ) := Fin (m + 1) → ℚ

variable {n q : ℕ} {K : RawBox n} {b g : ℝ[X]}

def cast (v : Coeffs n) : RowSpace n := fun i ↦ v i

/-- A fixed vector, including the top coefficient, on the full cube. -/
def Good (p : Bounds n) (u : RowSpace q) (v : RowSpace (n + q)) : Prop :=
  ∀ z ∈ Icc (0 : RowSpace n) 1, ∀ x ∈ Icc (0 : ℝ) 1,
    0 < rowDot (compactRow (numeratorPoly u * numeratorPoly (blend p.1 p.2 z)) x) v

theorem open_good (n q : ℕ) :
    IsOpen {y : Bounds n × RowSpace q × RowSpace (n + q) | Good y.1 y.2.1 y.2.2} := by
  let f (y : (Bounds n × RowSpace q × RowSpace (n + q)) × RowSpace n × ℝ) :=
    (y.1.2.1, blend y.1.1.1 y.1.1.2 y.2.1, y.2.2)
  have hc : Continuous f := by
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_ (by fun_prop))
    apply continuous_pi
    intro j
    simp only [blend]
    fun_prop
  have h := isOpen_universal_compact
    (show IsCompact (Icc (0 : RowSpace n) 1 ×ˢ Icc (0 : ℝ) 1) from
      isCompact_Icc.prod isCompact_Icc)
    (p := fun y : (Bounds n × RowSpace q × RowSpace (n + q)) × RowSpace n × ℝ ↦
      0 < rowDot (compactRow (numeratorPoly (f y).1 *
        numeratorPoly (f y).2.1) (f y).2.2) y.1.2.2)
    (isOpen_lt continuous_const ((continuous_rowDot _).comp
      (((continuous_product n q).comp hc).prodMk (by fun_prop))))
  simpa only [Good, f, Prod.forall, mem_prod, and_imp, forall_and_index,
    Set.setOf_forall, iInter_comm (ι := ℝ)] using h

private theorem approximate {p : Bounds n} {u : RowSpace q} {v : RowSpace (n + q)}
    (hg : Good p u v) : ∃ f : Coeffs (n + q), Good p u (cast f) := by
  have ho := (open_good n q).preimage
    (show Continuous (fun v : RowSpace (n + q) ↦ (p, u, v)) by fun_prop)
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp ho v hg
  choose f hf hε using fun i ↦ exists_rat_btwn (lt_add_of_pos_right (v i) he)
  refine ⟨f, hb (a := cast f) ((dist_pi_lt_iff he).mpr fun i ↦ ?_)⟩
  rw [Real.dist_eq, cast, abs_of_pos (sub_pos.mpr (hf i))]
  exact sub_lt_iff_lt_add'.mpr (hε i)

private theorem vector_at (hn : 0 < n) (hs : K.Stable) (hg : IsHurwitz g)
    (hd : g.natDegree = q) (h : Solved K g) :
    ∃ v : RowSpace (n + q), ∀ a, K.Contains a → ∀ x ∈ Icc (0 : ℝ) 1,
      0 < rowDot (compactRow (g * a) x) v := by
  subst q
  obtain ⟨v, hv⟩ := (row_criterion hn hs hg).mp h
  exact ⟨v, fun _ ha _ hx ↦ hv _ (row_mem g ha hx)⟩

theorem rational_at (H : EssentialContacts K b) (hq : 0 < q) {u : RowSpace q}
    (hd : (numeratorPoly u).natDegree = q) (hg : IsHurwitz (numeratorPoly u)) :
    ∃ f : Coeffs (n + q), Good (K.lower, K.upper) u (cast f) := by
  have hn := H.1.order
  obtain ⟨v, hv⟩ := vector_at (by omega) H.1.stable hg hd (repair H hg (by omega))
  exact approximate (v := v)
    (fun _ hz ↦ hv _ (K.contains_polynomial _ (Cover.mix_mem K hz)))

theorem Good.exact {u : RowSpace q} {v : RowSpace (n + q)}
    (h : Good (K.lower, K.upper) u v) (hs : K.Stable)
    (hd : (numeratorPoly u).natDegree = q) (hg : IsHurwitz (numeratorPoly u)) :
    (numeratorPoly v).natDegree = n + q ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe (numeratorPoly u * a) (numeratorPoly v) w := by
  have ht (a) (ha : K.Contains a) (x) (hx : x ∈ Icc (0 : ℝ) 1) :
      0 < rowDot (compactRow (numeratorPoly u * a) x) v := by
    obtain ⟨z, hz, he⟩ := Cover.mix_surj (K := K) (q := vec n a)
      ⟨fun i ↦ (ha.2 i).1, fun i ↦ (ha.2 i).2⟩
    have hh := h z hz x hx
    change blend K.lower K.upper z = vec n a at he
    simp only [he, from_vec ha.1.le] at hh
    exact hh
  have hm (a) (ha : K.Contains a) := (degree ha hg).trans (congrArg (n + ·) hd)
  constructor
  · have hp := ht _ (K.corner_contains 0) 1 ⟨zero_le_one, le_rfl⟩
    rw [rowDot_compactRow_one (hm _ (K.corner_contains 0)).le] at hp
    exact polynomial_degree v (left_ne_zero_of_mul hp.ne')
  · intro a ha
    apply (Segment.frequencySPR_iff_pairing_pos (Polytope.hurwitz_mul (hs _ ha) hg)).mpr
    intro w
    have hp : 0 < 1 + w^2 := by positivity
    have hr := ht _ ha (w^2 / (1 + w^2))
      ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩
    rw [rowDot_at_frequency (hm a ha).le] at hr
    exact (div_pos_iff_of_pos_right (pow_pos hp _)).mp hr

end

end SPR.General.FixedFactor
