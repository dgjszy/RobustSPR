import SPR.General.Lift.Sequence
import SPR.General.Success.RawRows

/-!
# Closed sets of normalized coefficients under a frozen leading extension
-/

namespace SPR.General.Constant

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- A homogeneous condition on the candidate. The condition itself is
independent of the ambient degree bound. -/
structure Restriction where
  test : ℝ[X] → Prop
  scale : ∀ b, test b → ∀ c : ℝ, 0 < c → test (C c * b)
  closed : ∀ m, IsClosed {x : RowSpace m | test (numeratorPoly x)}

/-- The extra restriction may include a zero endpoint coefficient. -/
def Rejects (K : RawBox n) (m : ℕ) (P : Restriction) : Prop :=
  ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ m → (∀ j, 0 ≤ b.coeff j) → P.test b →
    ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing a b w < 0

variable {P : Restriction}

theorem Rejects.extra (hr : Rejects K (n + 1) P) : Rejects K (n + 2) P := by
  intro b hb hd hn hc
  by_contra! h
  have ht := le_antisymm (RawBox.high_nonpos hd h) (hn _)
  have he : b.natDegree ≤ n + 1 := by
    by_contra! hgt
    have hx : b.natDegree = n + 2 := by omega
    exact leadingCoeff_ne_zero.mpr hb (by rw [leadingCoeff,hx,ht])
  obtain ⟨a,ha,w,hw⟩ := hr b hb he hn hc
  exact hw.not_ge (h a ha w)

private def bad (K : RawBox n) (y : ℝ × RowSpace m) : Prop :=
  ∃ a, K.Contains a ∧ ∃ w : ℝ,
    Segment.pairing (a + C y.1 * X^(n + 1)) (numeratorPoly y.2) w < 0

private theorem open_bad (K : RawBox n) :
    IsOpen {y : ℝ × RowSpace m | bad K y} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨a,ha,w,hw⟩
  let f (x : ℝ × RowSpace m) :=
    Segment.pairing (a + C x.1 * X^(n + 1)) (numeratorPoly x.2) w
  have hc : Continuous f := by
    have hu := (Pole.evaluation_continuous (n := m) (axis w)).comp (continuous_snd (X := ℝ))
    have hv : Continuous (fun x : ℝ × RowSpace m ↦
        Segment.value (a + C x.1 * X^(n + 1)) (axis w)) := by
      simp only [Segment.value, eval₂_add, eval₂_mul, eval₂_C, Complex.coe_algebraMap]
      fun_prop
    exact Complex.continuous_re.comp (hu.mul hv.star)
  apply Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds
    (show f y < 0 from hw))
  exact fun _ ht ↦ ⟨a,ha,w,ht⟩

/-- Compactness is needed only on the selected closed part of the coefficient simplex. -/
theorem Rejects.extend (hr : Rejects K m P) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, ∀ hd : 0 < δ, δ < r → Rejects (K.extend δ hd) m P := by
  let D := stdSimplex ℝ (Fin (m + 1)) ∩ {x : RowSpace m | P.test (numeratorPoly x)}
  have hc : IsCompact D := (isCompact_stdSimplex ℝ _).inter_right (P.closed m)
  have ho := isOpen_universal_compact (p := bad K) hc (open_bad K)
  have hmem : ∀ x ∈ D, bad K (0,x) := by
    intro x hx
    simpa only [bad,map_zero,zero_mul,add_zero] using
      hr _ (Pole.polynomial_ne hx.1) (natDegree_numeratorPoly_le x)
        (Pole.polynomial_nonneg hx.1) hx.2
  obtain ⟨r,hp,hball⟩ := Metric.isOpen_iff.mp ho 0 hmem
  refine ⟨r,hp,fun δ hd he b hb ht hn hs ↦ ?_⟩
  obtain ⟨x,hx,c,hu,hv⟩ := Pole.compact_vectors hb ht hn
  have hx' : x ∈ D := by
    refine ⟨hx,?_⟩
    change P.test (numeratorPoly x)
    rw [hv]
    exact P.scale _ hs c hu
  have hδ : δ ∈ Metric.ball (0 : ℝ) r := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
  obtain ⟨a,ha,w,hw⟩ := hball hδ _ hx'
  refine ⟨_,(K.contains_extend hd _).mpr ⟨a,ha,rfl⟩,w,?_⟩
  have hmul (q : ℝ[X]) : Segment.pairing q (C c * b) w = c * Segment.pairing q b w := by
    simp [Segment.pairing,Segment.value,Complex.mul_re,Complex.mul_im]
    ring
  change Segment.pairing (a + C δ * X^(n + 1)) (numeratorPoly x) w < 0 at hw
  rw [hv,hmul] at hw
  exact neg_of_mul_neg_right hw hu.le

end
end SPR.General.Constant
