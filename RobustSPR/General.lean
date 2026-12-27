import RobustSPR.Common
import RobustSPR.N3
import SPR.General.Recovery.Physical
import SPR.General.QuarticLift.Classify
import SPR.General.Success.EverySupport
import SPR.General.Adjacent.Translation
import SPR.General.Cover.Four
import SPR.General.FixedFactor.Uniform
import SPR.General.Prescribed.Ends
import SPR.General.Prescribed.Parity
import SPR.General.Marginals.Classification
import SPR.General.Signed.Equivalence
import SPR.N9.Split.Least
import SPR.N10.Split.Least
import SPR.N11.Split.Least
import SPR.General.Split.Exact
import SPR.General.WideBoxes.Synthesis
import SPR.General.RadiusBound.Synthesis

/-!
# Support, recovery, fixed factors and arbitrary-order synthesis
-/

namespace SPR.General.Direct

/-- At a given box, strict signs and negative columns detect stability
and exclusion of all nonzero weak directions of degree at most n. -/
theorem strictGrid {n : ℕ} (hn : 2 ≤ n) (K : WideBoxes.RawBox n) :
    K.Stable ∧ K.NegativeTests ↔ ∃ r : ℕ, r ≤ n + 1 ∧
      ∃ G : Split.Grid ℚ (n - 2) r, G.Regular ∧ Split.StrictBoth G.real K :=
  Split.fixed_iff hn

/-- Failure somewhere on an exact support is equivalent to meeting every
negative width set on each parity for some common rational data. No endpoint
variables occur on the right. Split.Hits specifies the linear prices. -/
theorem positionCriterion {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin (n + 1))) :
    RawFailsAt S ↔ ∃ r : ℕ, r ≤ n + 1 ∧
      ∃ G : Split.Grid ℚ (n - 2) r, G.Regular ∧ Split.Meets G.real S :=
  Split.failure_iff hn

/-- With the indicated fixed separators, squared frequencies and weights,
the listed positions are all individually necessary and jointly attainable.
Changing these data is outside the necessity statements. -/
theorem fixedGridPositions :
    Split.Least (n := 9) SPR.N9.Split.grid.real {0, 1, 4, 5, 8, 9} ∧
    Split.Least (n := 10) SPR.N10.Split.grid.real {0, 1, 4, 5, 8} ∧
    Split.Least (n := 11) SPR.N11.Split.grid.real {2, 5, 6, 9} :=
  ⟨SPR.N9.Split.least, SPR.N10.Split.least, SPR.N11.Split.least⟩

/-- Real endpoint signs are unrestricted. Membership is tested before
checking the order so a vanishing leader cannot be silently dropped. -/
theorem realEndpoints (n : ℕ) :
    (V n ↔ ∀ K : RealBox n, K.Stable → K.Solved) ∧
    (∀ S : Finset (Fin (n + 1)), RawFailsAt S ↔ ∃ K : RealBox n, K.Stable ∧
      (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧ ¬ K.Solved) :=
  ⟨RealBox.universal n, RealBox.failure⟩

/-- Exact simultaneous monic image, with the common scale eliminated by the
pairwise inequalities in RawBox.Projective. The same numerator witnesses both sides. -/
theorem projectiveEquivalence {n : ℕ} (K : WideBoxes.RawBox n) :
    (K.Stable ↔ ∀ p, K.Projective p → IsHurwitz p) ∧
    (∀ b : Polynomial ℝ, (∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
      ∀ p, K.Projective p → ∀ w : ℝ, 0 < ratioRe p b w) :=
  ⟨K.stable_iff_projective, K.ratio_iff_projective⟩

/-- For order at least two, equality of the exact monic images is
equivalent to one common positive factor for all endpoints. Equality of
all pointwise strict test sets gives the same identification. -/
theorem recoverBox {n : ℕ} (hn : 2 ≤ n) {K J : WideBoxes.RawBox n} (hs : K.Stable) :
    ((∀ p, K.Projective p ↔ J.Projective p) ↔ Recovery.Scaled K J) ∧
    ((∀ t : ℝ, 0 < t → Recovery.Same K J t) ↔ Recovery.Scaled K J) ∧
    ((∀ p, K.Projective p ↔ J.Projective p) →
      ∀ i, K.lower i < K.upper i ↔ J.lower i < J.upper i) :=
  ⟨Recovery.exact_image hn hs, Recovery.all_tests hn hs,
    fun h ↦ ((Recovery.exact_image hn hs).mp h).support⟩

/-- Rational squared frequencies chosen using the first box only.
A reading consists of the entire set of degree n numerators passing
one frequency, without requiring any one of them to pass other nodes. -/
theorem recoverAt {n : ℕ} (hn : 2 ≤ n) {K : WideBoxes.RawBox n} (hs : K.Stable) :
    ∃ t : Fin (n + 1) → ℚ, (∀ i, 0 < t i) ∧ ∀ J : WideBoxes.RawBox n, J.Stable →
      ((∀ i, ∀ b : Polynomial ℝ, b.natDegree = n →
        (Recovery.LocalTest K b (t i) ↔ Recovery.LocalTest J b (t i))) ↔
          Recovery.Scaled K J) := by
  obtain ⟨t,ht,h⟩ := Recovery.sample hn hs
  refine ⟨t,ht,fun J hj ↦ ?_⟩
  rw [← h J]
  exact forall_congr' fun i ↦ (Recovery.same_iff hn hs hj (by exact_mod_cast ht i)).symm

/-- No shorter list works at a full box even if comparison is restricted
to stable full boxes. This bound concerns identification, not feasibility. -/
theorem sampleCount {n m : ℕ} (hn : 2 ≤ n) {K : WideBoxes.RawBox n} (hs : K.Stable)
    (hw : ∀ i, K.lower i < K.upper i) :
    (∃ t : Fin m → ℚ, (∀ i, 0 < t i) ∧
      ∀ J : WideBoxes.RawBox n, J.Stable → (∀ i, J.lower i < J.upper i) →
        (∀ i, Recovery.Same K J (t i)) → (∀ p, K.Projective p ↔ J.Projective p)) ↔ n < m :=
  Recovery.sharp hn hs hw

/-- If the moving support is small, low readings already recover every
endpoint up to scale. The second box has no sparsity assumption. -/
theorem sparseRecovery {n : ℕ} (hn : 2 ≤ n) {K : WideBoxes.RawBox n} (hs : K.Stable)
    (S : Finset (Fin (n + 1))) (hm : ∀ i, K.lower i < K.upper i → i ∈ S)
    (hk : S.card < (n + 1) / 2) :
    ∃ t : Fin n → ℚ, (∀ i, 0 < t i) ∧ ∀ J : WideBoxes.RawBox n,
      (∀ i, Recovery.Same K J (t i)) ↔ Recovery.Scaled K J :=
  Recovery.sparse_sample hn hs S hm hk

/-- Freeze three powers above a moving leader. A missing strict higher
direction in the open slope interval forces a monic counterexample with
the original free indices. It may be necessary to change the endpoints. -/
theorem threeFrozen {m : ℕ} {J : WideBoxes.RawBox (m + 1)}
    {S : Finset (Fin (m + 2))} (hs : J.Stable)
    (hl : J.lower (Fin.last (m + 1)) < J.upper (Fin.last (m + 1)))
    (ht : ∀ i, J.lower i < J.upper i ↔ i ∈ S) (hf : ¬ QuarticLift.Strict J) :
    FailsAt (S.map (Fin.castLEEmb (by omega : m + 2 ≤ m + 4))) :=
  QuarticLift.at_support hs hl ht hf

/-- Exact support criterion for failure at arbitrarily small scales
within the family of three frozen coefficients in QuarticLift.Source. -/
theorem quarticCriterion {m : ℕ} {S : Finset (Fin (m + 2))}
    (hl : Fin.last (m + 1) ∈ S) :
    ((∃ J : WideBoxes.RawBox (m + 1), QuarticLift.OnSupport J S ∧ QuarticLift.Failing J) ↔
      ∃ J : WideBoxes.RawBox (m + 1), QuarticLift.OnSupport J S ∧ ¬ QuarticLift.Strict J) ∧
    ((∃ J : WideBoxes.RawBox (m + 1), QuarticLift.OnSupport J S ∧ QuarticLift.Failing J) ↔
      ∃ J : WideBoxes.RawBox (m + 1), QuarticLift.OnSupport J S ∧ ¬ QuarticLift.Direction J) :=
  QuarticLift.classification hl

/-- If this count never fails in even degree, every stable odd box with
a moving leader has a strict higher direction in the open interval. -/
theorem oddSlope {m : ℕ} {J : WideBoxes.RawBox (m + 1)} {S : Finset (Fin (m + 2))}
    (hs : J.Stable) (hl : J.lower (Fin.last (m + 1)) < J.upper (Fin.last (m + 1)))
    (ht : ∀ i, J.lower i < J.upper i ↔ i ∈ S)
    (ho : Odd (m + 1)) (hn : ¬ EvenCount S.card) : QuarticLift.Strict J :=
  QuarticLift.below hs hl ht ho hn

/-- The marginal intervals and the leading spread determine the exact
simultaneous family. Increasing the spread at fixed marginals shrinks it. -/
theorem normalizedSpread {n : ℕ} (K : WideBoxes.RawBox n) :
    (∀ p : Polynomial ℝ, K.Projective p ↔ K.envelope.Contains p ∧
      ∀ i j : Fin n, K.spread * K.envelope.lower i * p.coeff j ≤
        K.envelope.upper j * p.coeff i) ∧
    (∀ J : WideBoxes.RawBox n, K.envelope = J.envelope → K.spread ≤ J.spread →
      ∀ p, J.Projective p → K.Projective p) :=
  ⟨fun _ ↦ WideBoxes.RawBox.projective_spread, fun _ he hs _ ↦
    WideBoxes.RawBox.projective_antitone he hs⟩

/-- If each input has at least one fixed lower coefficient, even at an
unspecified index, the marginal intervals recover the entire support. -/
theorem recoverFrozen {n : ℕ} {K J : WideBoxes.RawBox n} (hk : K.FrozenBelow)
    (hj : J.FrozenBelow) (he : K.envelope = J.envelope) :
    (∀ p, K.Projective p ↔ J.Projective p) ∧
    (∀ i, K.lower i < K.upper i ↔ J.lower i < J.upper i) ∧
    (K.Stable ↔ J.Stable) ∧ (K.Solved ↔ J.Solved) :=
  hk.recover hj he

/-- Opposite means two stable full-width inputs with identical normalized
marginal intervals. The smaller spread excludes all nonzero weak numerators,
the larger admits a common strict numerator of exactly the given degree. -/
theorem sameMarginals (n : ℕ) :
    ¬ V n ↔ ∃ A B : WideBoxes.RawBox n, A.Opposite B :=
  opposite_iff

/-- Requiring their common independent envelope to be stable recovers
exactly the monic failure problem. -/
theorem stableMarginals (n : ℕ) :
    ¬ P n ↔ ∃ A B : WideBoxes.RawBox n, A.Opposite B ∧ A.envelope.Stable :=
  stable_opposite_iff

/-- A pair with opposite outcomes gives a full critical box between
the two spreads, deciding all stable inputs with these same marginals. -/
theorem marginalThreshold {n : ℕ} {K J : WideBoxes.RawBox n} (h : K.Opposite J) :
    ∃ A : WideBoxes.RawBox n, A.Stable ∧ A.Critical ∧ A.envelope = K.envelope ∧
      (∀ i, A.lower i < A.upper i) ∧ K.spread < A.spread ∧ A.spread < J.spread ∧
      ∀ B : WideBoxes.RawBox n, B.envelope = K.envelope → B.Stable →
        (B.Solved ↔ A.spread < B.spread) ∧ (B.NegativeTests ↔ B.spread < A.spread) :=
  h.threshold

/-- Two stable independent boxes with identical normalized intervals and
opposite solvability can have the same count only in the following two
cases. The n case exchanges the leading position for one lower position. -/
theorem marginalCount (n k : ℕ) :
    (∃ A B : WideBoxes.RawBox n, A.Ambiguous B ∧ A.active.card = k ∧ B.active.card = k) ↔
      (k = n ∧ ¬ P n) ∨ (k = n + 1 ∧ ¬ V n) :=
  marginal_count_iff n k

/-- With both the entire support and the marginal intervals fixed,
opposite outcomes are possible exactly at full support in a failing order. -/
theorem marginalSupport {n : ℕ} (S : Finset (Fin (n + 1))) :
    (∃ A B : WideBoxes.RawBox n, A.Ambiguous B ∧ A.active = S ∧ B.active = S) ↔
      S = Finset.univ ∧ ¬ V n :=
  marginal_support_iff S

/-- Regardless of the number and positions of the moving powers, a stable
box with the indicated support can use (X+1)^n as a common numerator. -/
theorem successfulSupport {n : ℕ} (S : Finset (Fin (n + 1))) :
    ∃ K : WideBoxes.RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      (Success.binomial n).natDegree = n ∧ ∀ a, K.Contains a →
        ∀ w : ℝ, 0 < ratioRe a (Success.binomial n) w :=
  Success.every_support S

/-- One fixed parity permits a common strict numerator of actual degree
n-1. A small positive top coefficient restores the required degree. -/
theorem parityProper {n : ℕ} (hn : 1 ≤ n) {K : WideBoxes.RawBox n} (hs : K.Stable)
    (hf : (∀ i : Fin (n + 1), i.val % 2 = 0 → K.lower i = K.upper i) ∨
      (∀ i : Fin (n + 1), i.val % 2 = 1 → K.lower i = K.upper i)) :
    ∃ b : Polynomial ℝ, b.natDegree + 1 = n ∧
      (∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
        (b + Polynomial.C e * Polynomial.X^n).natDegree = n ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + Polynomial.C e * Polynomial.X^n) w := by
  obtain ⟨b, hd, hb⟩ := WideBoxes.RawBox.proper_parity hn hs hf
  exact ⟨b, hd, hb, WideBoxes.RawBox.pad_leading hs (by omega) hb⟩

/-- For any exact support that admits a counterexample, both parities
must be represented and every larger support admits a counterexample. -/
theorem failedSupport {n : ℕ} {S : Finset (Fin (n + 1))} (h : RawFailsAt S) :
    2 ≤ S.card ∧ (∃ i ∈ S, (i : ℕ) % 2 = 0) ∧ (∃ j ∈ S, (j : ℕ) % 2 = 1) ∧
      ∀ T, S ⊆ T → RawFailsAt T :=
  ⟨h.necessary.2.1, h.necessary.2.2.1, h.necessary.2.2.2, fun _ ht ↦ h.mono ht⟩

/-- A monic theorem of odd degree suffices for the preceding even
degree, with all coefficients including the leader free to vary. -/
theorem evenRawOfNextMonic {n : ℕ} (hn : Even n) (hp : P (n + 1)) :
    ∀ K : WideBoxes.RawBox n, K.Stable →
      ∃ b : Polynomial ℝ, b.natDegree = n ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w :=
  raw_even_of_monic_succ hn hp

/-- A counterexample on S at even order would yield a monic one
at the next order on S or on its reflection, with the same count. -/
theorem evenPositions {n : ℕ} (hn : Even n) {S : Finset (Fin (n + 1))}
    (hf : RawFailsAt S) : FailsAt S ∨ FailsAt (S.map Fin.revPerm.toEmbedding) :=
  hf.even_succ hn

/-- At even order a failing support in one of its two orientations
already excludes all nonzero nonnegative coefficient vectors of one
degree higher. The same orientation works at every subsequent order. -/
theorem evenTail {n : ℕ} (hn : Even n) (S : Finset (Fin (n + 1))) :
    RawFailsAt S ↔ ∃ T : Finset (Fin (n + 1)),
      (T = S ∨ T = S.map Fin.revPerm.toEmbedding) ∧ HighFailure T ∧
      ∀ m : ℕ, ∀ hm : n + 1 ≤ m, FailsAt (T.map (Fin.castLEEmb hm)) := by
  constructor
  · intro h
    rcases (even_iff_high hn).mp h with he | he
    · exact ⟨_, Or.inl rfl, he, fun _ hm ↦ he.monic hm⟩
    · exact ⟨_, Or.inr rfl, he, fun _ hm ↦ he.monic hm⟩
  · rintro ⟨T, h, ht, _⟩
    apply (even_iff_high hn).mpr
    rcases h with rfl | rfl
    · exact Or.inl ht
    · exact Or.inr ht

/-- Choose a single sequence of positive frozen leading coefficients
below arbitrary prescribed caps. Every prefix is stable and fails. -/
theorem fixedSequence {n : ℕ} {T : Finset (Fin (n + 1))} (h : HighFailure T)
    {u : ℕ → ℝ} (hu : ∀ m, 0 < u m) :
    ∃ J : ∀ m : ℕ, WideBoxes.RawBox (n + m),
      (∀ i, (J 0).lower i < (J 0).upper i ↔ i ∈ T) ∧
      (∀ m, (J m).Stable ∧ (J m).Blocks (n + m + 1) ∧ ¬ (J m).Solved) ∧
      ∀ m, ∃ δ : ℝ, ∃ hd : 0 < δ, δ < u m ∧ J (m + 1) = (J m).extend δ hd := by
  obtain ⟨K, hs, ht, hb⟩ := h
  obtain ⟨J, he, hj, hw⟩ := hb.sequence hs hu
  exact ⟨J, by rwa [he], hj, hw⟩

/-- One occurrence in even degree is equivalent to eventual occurrence
at every degree, both for the raw and for the monic problems. -/
theorem eventualCount (k : ℕ) :
    (EvenCount k ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → MonicCount n k) ∧
    (EvenCount k ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → FailureCount n k) :=
  even_tail_iff k

/-- Below this threshold a failure would require two individually
solvable directions with strictly positive determinant at all positive points. -/
theorem oddException {n : ℕ} {S : Finset (Fin (n + 1))} {K : WideBoxes.RawBox n}
    (hs : K.Stable) (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (he : ¬ EvenCount S.card) :
    ¬ K.Solved ↔ Odd n ∧ K.Incompatible :=
  WideBoxes.RawBox.below_eventual hs ht he

/-- Decision on a given stable box. At most n+1 tests suffice, all
at finite positive real frequencies on four actual corners. -/
theorem finiteFailure {n : ℕ} {K : WideBoxes.RawBox n} (hs : K.Stable) :
    (¬ ∃ b : Polynomial ℝ, b.natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ∃ k : ℕ, k ≤ n + 1 ∧ ∃ (v : Fin k → Fin 4) (f w : Fin k → ℝ),
      (∀ i, 0 < f i) ∧ (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
      ∀ j : Fin (n + 1), (∑ i, w i * moment (K.corner (v i)) (f i) j) ≤ 0 :=
  ⟨Witness.obstruction_of_failure hs, Witness.failure_of_obstruction hs⟩

/-- A failed proper subbox, exclusion of every nonzero weak polynomial,
and strict rational tests on the original endpoints are equivalent.
Proper inclusion requires only one strict inequality at one endpoint. -/
theorem robustFailure {n : ℕ} {K : WideBoxes.RawBox n} (hs : K.Stable) :
    ((∃ J, WideBoxes.RawBox.Proper J K ∧ ¬ J.Solved) ↔ K.NegativeTests) ∧
    (K.NegativeTests ↔
      ∃ k : ℕ, k ≤ n + 1 ∧ ∃ (v : Fin k → Fin 4) (q w : Fin k → ℚ),
        (∀ i, 0 < q i) ∧ (∀ i, 0 < w i) ∧
        ∀ j : Fin (n + 1), (∑ i, (w i : ℝ) * moment (K.corner (v i)) (q i) j) < 0) :=
  ⟨(WideBoxes.RawBox.proper_failure_iff hs).trans (Witness.strict_iff hs).symm,
    Witness.strict_iff hs⟩

/-- Every failing support also admits a failure for which every proper
closed subbox succeeds, even an extreme slice of the leading interval. -/
theorem minimalFailure {n : ℕ} (S : Finset (Fin (n + 1))) :
    RawFailsAt S ↔ ∃ J : WideBoxes.RawBox n, J.Stable ∧
      (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧ ¬ J.Solved ∧
      ∀ K, WideBoxes.RawBox.Proper K J → K.Solved := by
  constructor
  · intro h
    obtain ⟨J, hs, ht, hc, hp⟩ := h.minimal
    exact ⟨J, hs, ht, hc.1, hp⟩
  · rintro ⟨J, hs, ht, hf, _⟩
    exact ⟨J, hs, ht, hf⟩

/-- Continuous strictly nested stable boxes have just one transition
when both outcomes occur. Only one endpoint needs to change between
any two parameters, and any frozen positions are allowed. -/
theorem transition {n : ℕ} {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [LinearOrder T] {K : T → WideBoxes.RawBox n} (hs : ∀ t, (K t).Stable)
    (hl : Continuous fun t ↦ (K t).lower) (hu : Continuous fun t ↦ (K t).upper)
    (hi : ∀ r t : T, r < t → (K r).Proper (K t))
    {s f : T} (h₀ : (K s).Solved) (h₁ : ¬ (K f).Solved) :
    ∃ c, s < c ∧ c ≤ f ∧
      (∀ t, (K t).Solved ↔ t < c) ∧ (∀ t, (K t).NegativeTests ↔ c < t) :=
  Witness.crossing hs hl hu hi h₀ h₁

/-- On prescribed positions, existence of a counterexample is equivalent
to rational endpoints and at most n+1 positive rational frequency tests.
The indicated positive rational sum is strictly negative in every column.
Frozen positions stay frozen, but their fixed values may change. -/
theorem rationalWitness {n : ℕ} (S : Finset (Fin (n + 1))) :
    RawFailsAt S ↔
      ∃ K : WideBoxes.RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
        (∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u) ∧
        ∃ k : ℕ, k ≤ n + 1 ∧ ∃ (v : Fin k → Fin 4) (q w : Fin k → ℚ),
          (∀ i, 0 < q i) ∧ (∀ i, 0 < w i) ∧
          ∀ j : Fin (n + 1), (∑ i, (w i : ℝ) * moment (K.corner (v i)) (q i) j) < 0 := by
  constructor
  · intro hf
    have hn : 1 ≤ n := le_trans (by decide) hf.necessary.1
    obtain ⟨K, hs, ht, hh⟩ := hf
    obtain ⟨J, hj, hu, hneg⟩ := WideBoxes.RawBox.outer_negative hn hs hh
    obtain ⟨k, hk, v, q, w, hq, hw, h⟩ := Witness.finite_tests hneg
    obtain ⟨L, hl, hy, hr, r, hp, hn⟩ := Witness.Negative.rational (K := J) h hw hj
    exact ⟨L, hl, fun i ↦ (hy i).trans ((hu i).trans (ht i)), hr, k, hk, v, q, r, hq, hp, hn⟩
  · rintro ⟨K, hs, ht, _, k, _, v, q, w, _, hw, hn⟩
    have h : Witness.Negative K.lower K.upper v q (fun i ↦ w i) := hn
    exact ⟨K, hs, ht, Witness.Negative.excludes (K := K) h
      (fun i ↦ by exact_mod_cast (hw i).le) hs⟩

/-- On any failing support and for any prescribed retained fraction
below one, there is a rational box excluding all weak directions.
Four rational polynomials of exact degree n suffice for all subboxes
retaining at most that fraction of any one active interval.
The polynomial is selected once for the entire subbox. -/
theorem fourNumerators {n : ℕ} (S : Finset (Fin (n + 1))) {θ : ℝ} (hθ : θ < 1) :
    RawFailsAt S ↔
      ∃ K : WideBoxes.RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
        (∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u) ∧
        K.NegativeTests ∧ Cover.Four K θ := by
  constructor
  · intro h
    obtain ⟨K, hs, ht, hr, k, _, v, q, w, _, hw, hn⟩ := (rationalWitness S).mp h
    have hcol : Witness.Negative K.lower K.upper v q (fun i ↦ w i) := hn
    exact Cover.four hs ht hr
      (hcol.tests (fun i ↦ by exact_mod_cast (hw i).le) hs) hθ
  · rintro ⟨K, hs, ht, _, hn, _⟩
    exact ⟨K, hs, ht, fun h ↦ Witness.not_tests hs h hn⟩

/-- On each failing support there is a critical box with exactly n+1
contact coordinates. Every positive dependence of actual contact rows
uses all of them, counting each compactification endpoint just once. -/
theorem essentialContacts {n : ℕ} (S : Finset (Fin (n + 1))) :
    RawFailsAt S ↔ ∃ J : WideBoxes.RawBox n,
      (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧ ∃ b, Essential.EssentialContacts J b := by
  constructor
  · intro h
    refine Essential.at_support ?_ h
    by_contra! hn
    obtain ⟨K, hs, _, hf⟩ := h
    exact hf (N3.through_three (by omega) K hs)
  · rintro ⟨J, ht, _, H⟩
    exact ⟨J, H.1.stable, ht, H.1.failed⟩

/-- Fix a retained fraction in [0,1). Every failing support admits a
rational strictly excluded box on which exactly two preselected rational
numerators suffice for all qualifying subboxes. One real numerator is
impossible. The same pair works outside opposite corner neighborhoods. -/
theorem twoNumerators {n : ℕ} (S : Finset (Fin (n + 1))) {θ : ℝ}
    (h₀ : 0 ≤ θ) (hθ : θ < 1) :
    RawFailsAt S ↔
      ∃ K : WideBoxes.RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
        (∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u) ∧ K.NegativeTests ∧
        Essential.Paired K S θ ∧ Cover.Two K θ ∧ ¬Cover.One K θ := by
  constructor
  · intro h
    obtain ⟨K, hs, ht, hr, hn, hp⟩ := Essential.paired ((essentialContacts S).mp h) hθ
    exact ⟨K, hs, ht, hr, hn, hp, hp.two hs ht,
      Cover.not_one hs (fun h ↦ Witness.not_tests hs h hn) h₀⟩
  · rintro ⟨K, hs, ht, _, hn, _⟩
    exact ⟨K, hs, ht, fun h ↦ Witness.not_tests hs h hn⟩

/-- For a weakly feasible but strictly failed independent box, a prescribed
stable factor on every denominator works exactly when the original contacts
do not contain a long enough alternation. Degree n always suffices.
The product family keeps all coefficient correlations. -/
theorem fixedFactorCriterion {n : ℕ} {K : WideBoxes.RawBox n} {b g : Polynomial ℝ}
    (H : Regular.Weak K b) (hg : IsHurwitz g) :
    (FixedFactor.Solved K g ↔ ¬FixedFactor.Alternating K b g.natDegree) ∧
      (n ≤ g.natDegree → FixedFactor.Solved K g) :=
  ⟨by rw [← FixedFactor.failure_iff H hg, not_not], FixedFactor.sufficient H hg⟩

/-- One and the same failed box on this support can be repaired by
every nonconstant stable factor, with the numerator chosen after the factor. -/
theorem singleFactorRepair {n : ℕ} (S : Finset (Fin (n + 1))) :
    RawFailsAt S ↔ ∃ K : WideBoxes.RawBox n, K.Stable ∧
      (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧ ¬K.Solved ∧
      ∀ g : Polynomial ℝ, IsHurwitz g → 0 < g.natDegree → FixedFactor.Solved K g := by
  constructor
  · intro hf
    obtain ⟨K, ht, _, H⟩ := (essentialContacts S).mp hf
    exact ⟨K, H.1.stable, ht, H.1.failed, fun _ ↦ FixedFactor.repair H⟩
  · rintro ⟨K, hs, ht, hf, _⟩
    exact ⟨K, hs, ht, hf⟩

/-- For any prescribed compact set of positive-degree stable factors of
equal degree, a finite list of rational numerators suffices on a rational
strictly excluded example. Two original-degree tests work on its subboxes. -/
theorem uniformFactorRepair {n q : ℕ} (S : Finset (Fin (n + 1))) {θ : ℝ}
    (h₀ : 0 ≤ θ) (hθ : θ < 1) (hq : 0 < q) {D : Set (RowSpace q)} (hc : IsCompact D)
    (hg : ∀ u ∈ D, (numeratorPoly u).natDegree = q ∧ IsHurwitz (numeratorPoly u)) :
    RawFailsAt S ↔
      ∃ K : WideBoxes.RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
        (∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u) ∧ K.NegativeTests ∧
        Cover.Two K θ ∧ ¬Cover.One K θ ∧ FixedFactor.FiniteList K D := by
  constructor
  · intro h
    obtain ⟨K, hs, ht, hr, hn, hp, hF⟩ :=
      FixedFactor.uniform ((essentialContacts S).mp h) hθ hq hc hg
    exact ⟨K, hs, ht, hr, hn, hp.two hs ht,
      Cover.not_one hs (fun h ↦ Witness.not_tests hs h hn) h₀, hF⟩
  · rintro ⟨K, hs, ht, _, hn, _⟩
    exact ⟨K, hs, ht, fun h ↦ Witness.not_tests hs h hn⟩

/-- Failure after multiplying every denominator by a prescribed s+r
occurs on S exactly when one orientation admits a blocked end. Equivalently
every prescribed compact set of stable factors of a common degree can
be excluded by one strictly failed example on S. -/
theorem prescribedPole {n : ℕ} (S : Finset (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    (Prescribed.Fails S r ↔ HighFailure S ∨ HighFailure (S.map Fin.revPerm.toEmbedding)) ∧
    (Prescribed.Fails S r ↔ Prescribed.Uniform S) := by
  obtain ⟨h, h'⟩ := Prescribed.pole_iff (S := S) hr
  exact ⟨h, h.trans h'⟩

/-- Adding a sign test at the prescribed pole detects precisely the
supports admitting failure, even when neither end can be blocked. -/
theorem signedPole {n : ℕ} (S : Finset (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    RawFailsAt S ↔ ∃ K : WideBoxes.RawBox n, K.Stable ∧
      (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      ¬ ∃ f, Prescribed.Works K r f ∧ f.eval (-r) ≤ 0 := by
  constructor
  · intro h
    obtain ⟨K, hs, ht, _, he⟩ := (Prescribed.signed_iff hr).mp h
    exact ⟨K, hs, ht, he⟩
  · rintro ⟨K, hs, ht, he⟩
    refine ⟨K, hs, ht, fun h ↦ ?_⟩
    obtain ⟨f, hw, hn⟩ := Prescribed.negative_of_solved hr hs h
    exact he ⟨f, hw, hn.le⟩

/-- The eventual count threshold is also detected with one prescribed
pole at any one order, including odd orders. -/
theorem poleCount (k : ℕ) {r : ℝ} (hr : 0 < r) :
    EvenCount k ↔ ∃ (n : ℕ) (S : Finset (Fin (n + 1))), S.card = k ∧ Prescribed.Fails S r :=
  Prescribed.even_count hr

/-- In even degree, for any given compact collection of stable factors
of the same positive degree, a common rational change of units can switch
all product answers. Both original boxes strictly exclude weak solutions. -/
theorem factorComparison {n q : ℕ} (S : Finset (Fin (n + 1))) (hn : Even n)
    (hq : 0 < q) {D : Set (RowSpace q)} (hc : IsCompact D) (hg : Prescribed.Factors D) :
    RawFailsAt S ↔ ∃ K J : WideBoxes.RawBox n, Prescribed.Rescaled K J ∧
      (∀ B ∈ ({K, J} : Set (WideBoxes.RawBox n)), B.Stable ∧
        (∀ i, B.lower i < B.upper i ↔ i ∈ S) ∧
        (∀ i, ∃ l u : ℚ, B.lower i = l ∧ B.upper i = u) ∧ B.NegativeTests) ∧
      FixedFactor.FiniteList K D ∧ Prescribed.Excludes J D := by
  constructor
  · intro h
    obtain ⟨K, hs, ht, hr, he, _, _, hl⟩ :=
      (uniformFactorRepair S le_rfl zero_lt_one hq hc hg).mp h
    obtain ⟨J, hw, hj, hJ⟩ := Prescribed.rescale hs (Prescribed.blocks hs he hn) hc hg
    refine ⟨K, J, hw, ?_, hl, hJ⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl | rfl)
    · exact ⟨hs, ht, hr, he⟩
    · exact ⟨hj, fun i ↦ (hw.support i).trans (ht i), hw.rational hr, hw.negative he⟩
  · rintro ⟨K, J, _, hb, _⟩
    obtain ⟨hs, ht, _, he⟩ := hb K (by simp)
    exact ⟨K, hs, ht, fun h ↦ Witness.not_tests hs h he⟩

/-- On one stable box the working r > 0 form an open interval,
possibly empty. If the original box fails, the sign at the pole
is uniform across all parameters and all admissible numerators. -/
theorem poleInterval {n : ℕ} {K : WideBoxes.RawBox n} (hs : K.Stable) :
    IsOpen (Prescribed.domain K) ∧ Set.OrdConnected (Prescribed.domain K) ∧
      (¬K.Solved →
        (∀ r : ℝ, 0 < r → ∀ f, Prescribed.Works K r f → 0 < f.eval (-r)) ∨
        (∀ r : ℝ, 0 < r → ∀ f, Prescribed.Works K r f → f.eval (-r) < 0)) :=
  ⟨Prescribed.open_domain hs, Prescribed.interval hs, Prescribed.orientation hs⟩

/-- The bounded ends of any nonempty interval of working real poles
are detected on the original and the reversed box separately. -/
theorem poleEndpoints {n : ℕ} {K : WideBoxes.RawBox n} (hs : K.Stable)
    (hne : (Prescribed.domain K).Nonempty) :
    (K.Blocks (n + 1) ↔ BddAbove (Prescribed.domain K)) ∧
    (K.flip.Blocks (n + 1) ↔ ∃ m : ℝ, 0 < m ∧ ∀ r ∈ Prescribed.domain K, m ≤ r) :=
  Prescribed.endpoints hs hne

/-- For an interior adjacent pair the interval is nonempty, with
either both ends bounded away from zero and infinity or neither.
Parity determines the sign test at any prescribed parameter. -/
theorem adjacentPole {n j : ℕ} {K : WideBoxes.RawBox n}
    (hs : K.Stable) (hl : 1 ≤ j) (hu : j + 1 < n)
    (hk : ∀ i, (i : Fin (n + 1)).val ≠ j → i.val ≠ j + 1 → K.lower i = K.upper i) :
    (Prescribed.domain K).Nonempty ∧
      (¬ K.NegativeTests → Prescribed.domain K = Set.Ioi 0) ∧
      (K.NegativeTests → ∃ l u : ℝ, 0 < l ∧ Prescribed.domain K ⊆ Set.Icc l u) ∧
      ∀ r : ℝ, 0 < r → (K.Solved ↔
        ∃ f, Prescribed.Works K r f ∧ (-1 : ℝ)^j * f.eval (-r) ≤ 0) := by
  obtain ⟨hne, hfull, hboth⟩ := Prescribed.pair_range hs hl hu hk
  exact ⟨hne, hfull, hboth, fun _ ↦ Prescribed.parity_iff hs hl hu hk⟩

/-- A test for one given stable box. Compatible means two separate
frequency conditions with a normalization at r and an inequality at -r,
as specified in General/Lift/Test.lean. Any prescribed positive r works. -/
theorem twoDirections {n : ℕ} {K : WideBoxes.RawBox n} (hs : K.Stable)
    {r : ℝ} (hr : 0 < r) :
    (∃ b : Polynomial ℝ, b.natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔ K.Compatible r :=
  WideBoxes.RawBox.solved_iff_compatible hs hr

/-- Varying only the first two or only the last two coefficients never
obstructs synthesis. In the latter case the leading interval may move. -/
theorem endPair {n : ℕ} {K : WideBoxes.RawBox n} (hs : K.Stable)
    (h : (∀ i, 2 ≤ (i : Fin (n + 1)).val → K.lower i = K.upper i) ∨
      (∀ i, (i : Fin (n + 1)).val + 2 ≤ n → K.lower i = K.upper i)) : K.Solved := by
  by_cases hn : 2 ≤ n
  · exact h.elim (WideBoxes.RawBox.lowest hn hs) (WideBoxes.RawBox.highest hn hs)
  · exact N3.through_three (by omega) K hs

/-- For an interior adjacent pair, a weak Laurent test allowing both
extra powers is exact. Extended only imposes two coefficient signs
and punctured-axis weak inequalities against s*a. -/
theorem adjacentCriterion {n j : ℕ} {K : WideBoxes.RawBox n}
    (hs : K.Stable) (hl : 1 ≤ j) (hu : j + 1 < n)
    (hk : ∀ i, (i : Fin (n + 1)).val ≠ j → i.val ≠ j + 1 → K.lower i = K.upper i) :
    (K.Solved ↔ ∃ g : Polynomial ℝ, Adjacent.Extended K g ∧
      (0 < g.coeff 0 ∨ 0 < g.coeff (n + 2))) ∧
    (K.NegativeTests ↔ ∀ g, Adjacent.Extended K g → g = 0) := by
  obtain ⟨_, h⟩ := Adjacent.direction_of_pair hs hl hu hk
  exact ⟨h.solved_iff hs, h.negative_iff hs⟩

/-- Any failure on the two consecutive powers j and j+1 could be
translated after arbitrary padding at either end, including at odd order.
Such a failure would force the eventual minimum to be two. -/
theorem adjacentTail {n j : ℕ} (h : RawFailsAt (Adjacent.pair (n + 1) j)) :
    1 ≤ j ∧ j + 1 < n ∧ EvenCount 2 ∧
      ∀ m p : ℕ, n + p ≤ m → FailsAt (Adjacent.pair m (p + j)) :=
  ⟨(Adjacent.interior h).1, (Adjacent.interior h).2, Adjacent.even_count h,
    fun _ p hm ↦ Adjacent.translate h p hm⟩

/-- At each fixed order a count threshold exists. The value n+2 means
that no independent stable box of that order fails. -/
theorem threshold (n : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ n + 2 ∧
      ∀ k : ℕ, FailureCount n k ↔ m ≤ k ∧ k ≤ n + 1 :=
  count_threshold n

end SPR.General.Direct

namespace SPR.General.Direct

/-- If every interior upper endpoint is at least one hundred thousand times
its positive lower endpoint, a stable ordinary box has one exact-degree
strict numerator. Both endpoint intervals may vary or degenerate. -/
theorem uniformWideSynthesis {n : ℕ} (hn : 1 ≤ n) (K : WideBoxes.RawBox n)
    (hs : K.Stable) (hw : K.Wide) :
    ∃ b : Polynomial ℝ, b.natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w :=
  WideBoxes.uniformSynthesis n hn K hs hw

/-- One monic numerator of the same degree and with nonzero constant term,
chosen from the center alone, works in every nonzero ordinary half-width
direction through the closed fraction 100 / 749 of its Hurwitz radius. -/
theorem uniformHurwitzRadiusBound {n : ℕ} (hn : 1 ≤ n)
    (c : Polynomial ℝ) (hc : c.Monic) (hd : c.natDegree = n) (hs : IsHurwitz c) :
    ∃ b : Polynomial ℝ, b.Monic ∧ b.natDegree = n ∧ b.coeff 0 ≠ 0 ∧
      ∀ (h : RadiusBound.Direction n) (t : ℝ) (ht : 0 ≤ t),
        t ≤ (100 / 749 : ℝ) * RadiusBound.hurwitzRadius c h →
        ∀ a : Polynomial ℝ, (RadiusBound.box c h t ht).Contains a →
          ∀ w : ℝ, 0 < ratioRe a b w :=
  RadiusBound.uniformSynthesis hn c hc hd hs

end SPR.General.Direct
