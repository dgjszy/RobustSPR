import SPR.General.Essential.Rational

/-!
# Two preselected rational numerators are sharp

The box can depend on the retained fraction. It has rational endpoints
and excludes even nonzero weak directions. Each eligible subbox uses a
single member of the pair at all real frequencies. One real polynomial
could already serve every point box and is therefore impossible.
-/

namespace SPR.General

open Polynomial WideBoxes Set Essential

noncomputable section

variable {n : ℕ} {K : RawBox n} {S : Finset (Fin (n + 1))} {θ : ℝ}

namespace Cover

/-- One real polynomial for all indicated subboxes. -/
def One (K : RawBox n) (θ : ℝ) : Prop :=
  ∃ b : ℝ[X], b.natDegree = n ∧ ∀ J : RawBox n, Narrow K J θ →
    ∀ a, J.Contains a → ∀ w : ℝ, 0 < ratioRe a b w

/-- Two rational polynomials fixed before the subbox is specified. -/
def Two (K : RawBox n) (θ : ℝ) : Prop :=
  ∃ b : RationalPair n,
    (∀ s, (polynomial (fun i ↦ (b s i : ℝ))).natDegree = n) ∧
    ∀ J : RawBox n, Narrow K J θ → ∃ s, ∀ a, J.Contains a → ∀ w : ℝ,
      0 < ratioRe a (polynomial (fun i ↦ (b s i : ℝ))) w

theorem Two.solved {J : RawBox n} (h : Two K θ) (hj : Narrow K J θ) : J.Solved := by
  obtain ⟨b, hd, hb⟩ := h
  obtain ⟨s, hs⟩ := hb J hj
  exact ⟨_, hd s, hs⟩

theorem not_one (hs : K.Stable) (hf : ¬K.Solved) (hθ : 0 ≤ θ) : ¬One K θ := by
  let S := Finset.univ.filter (fun i ↦ K.lower i < K.upper i)
  have hh : RawFailsAt S := ⟨K, hs, by simp [S], hf⟩
  obtain ⟨i, hi, _⟩ := hh.necessary.2.2.1
  have hw := (Finset.mem_filter.mp hi).2
  rintro ⟨b, hd, hb⟩
  apply hf
  refine ⟨b, hd, fun a ha ↦ ?_⟩
  let J : RawBox n := {
    lower := vec n a
    upper := vec n a
    positive := K.coeff_pos ha
    ordered _ := le_rfl }
  exact hb J ⟨ha.2, i, hw, (sub_self _).trans_le
    (mul_nonneg hθ (sub_nonneg.mpr hw.le))⟩ a ⟨ha.1, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

end Cover

namespace Essential

/-- Each vector is strict off a prescribed relative open neighborhood
of its vertex, uniformly over all denominators and both compact ends. -/
def Paired (K : RawBox n) (S : Finset (Fin (n + 1))) (θ : ℝ) : Prop :=
  ∃ a, ∃ b : RationalPair n,
    Patches K.lower K.upper S ((1 - θ) / 2) a (fun s i ↦ b s i)

theorem Paired.two (h : Paired K S θ) (hs : K.Stable)
    (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S) : Cover.Two K θ := by
  obtain ⟨a, b, hb⟩ := h
  refine ⟨b, fun s ↦ polynomial_degree _ (hb s).1.ne', fun J hj ↦ ?_⟩
  obtain ⟨g, hg⟩ := hj.one_label ht
  obtain ⟨s, hsub⟩ := select S ((1 - θ) / 2) a g
  have hjs : J.Stable := by
    intro p hp
    exact hs p ⟨hp.1, fun i ↦ ⟨(hj.1 i).1.trans (hp.2 i).1, (hp.2 i).2.trans (hj.1 i).2⟩⟩
  refine ⟨s, (J.solution_of_rows hjs (fun i ↦ b s i) ?_).2⟩
  rintro _ ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩
  obtain ⟨z, hz, he⟩ := hg q hq
  have hh := (hb s).2 z (hsub hz) x hx
  change blend K.lower K.upper z = q at he
  rw [he] at hh
  exact hh

/-- A failed collection of sources must meet both open neighborhoods.
The collection need not itself be a box, finite or closed. -/
theorem Paired.necessary (h : Paired K S θ) (hs : K.Stable) :
    ∃ a, ∀ A : Set (RowSpace n), A ⊆ Icc K.lower K.upper →
      (¬∃ b : ℝ[X], b.natDegree = n ∧
        ∀ q ∈ A, ∀ w : ℝ, 0 < ratioRe (numeratorPoly q) b w) →
      ∀ s, ∃ q ∈ A, q ∉ Cover.mix K '' outside S ((1 - θ) / 2) a s := by
  obtain ⟨a, b, hb⟩ := h
  refine ⟨a, fun A hA hf s ↦ ?_⟩
  by_contra! hsub
  apply hf
  refine ⟨_, polynomial_degree (fun i ↦ (b s i : ℝ)) (hb s).1.ne', fun q hq ↦ ?_⟩
  have hm := K.contains_polynomial q (fun i ↦ ⟨(hA hq).1 i, (hA hq).2 i⟩)
  apply (Segment.frequencySPR_iff_pairing_pos (hs _ hm)).mpr
  intro w
  obtain ⟨z, hz, he⟩ := hsub q hq
  have ht : 0 < 1 + w^2 := by positivity
  have hh := (hb s).2 z hz (w^2 / (1+w^2))
    ⟨by positivity, (div_le_one ht).mpr (by linarith)⟩
  change blend K.lower K.upper z = q at he
  rw [he, rowDot_at_frequency hm.1.le] at hh
  exact (div_pos_iff_of_pos_right (pow_pos ht n)).mp hh

/-- Select the critical point without changing which powers move. -/
theorem at_support (hn : 4 ≤ n) (hf : RawFailsAt S) :
    ∃ J : RawBox n, (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      ∃ b, EssentialContacts J b := by
  obtain ⟨K, hs, ht, hk⟩ := hf
  obtain ⟨c, hc, hcrit, _⟩ := RawBox.cut_threshold hs hk
  obtain ⟨J, hw, hb⟩ := essential_widths hn (RawBox.cut_stable hs c) hcrit
  refine ⟨J, fun i ↦ ?_, hb⟩
  rw [← sub_pos, hw, sub_pos, RawBox.cut_support hc, ht]

/-- Rational exclusion and two rational tests, before conversion back
to the original frequency conditions. -/
theorem paired_with {U : Set (RowSpace n × RowSpace n)} (ho : IsOpen U)
    (h : ∃ J : RawBox n, (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      (J.lower, J.upper) ∈ U ∧ ∃ b, EssentialContacts J b) (hθ : θ < 1) :
    ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      (∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u) ∧ K.NegativeTests ∧
      (K.lower, K.upper) ∈ U ∧ Paired K S θ := by
  obtain ⟨J, ht, hm, b, H⟩ := h
  obtain ⟨a, v, hv⟩ := patches H ht (show 0 < (1 - θ) / 2 by linarith)
  obtain ⟨L, hl, ha, hn, hL, hp⟩ := enlarge_with ho hm H.1.stable ht H.1.failed hv
  obtain ⟨K, hs, hu, hr, hk, hK, hb⟩ := rational_with ho hL hl ha hn hp
  exact ⟨K, hs, hu, hr, hk, hK, a, hb⟩

/-- No further open conditions are required for the two numerator result. -/
theorem paired (h : ∃ J : RawBox n, (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
    ∃ b, EssentialContacts J b) (hθ : θ < 1) :
    ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      (∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u) ∧ K.NegativeTests ∧ Paired K S θ := by
  obtain ⟨J, ht, b, H⟩ := h
  obtain ⟨K, hs, hu, hr, hk, _, hb⟩ := paired_with isOpen_univ
    ⟨J, ht, mem_univ _, b, H⟩ hθ
  exact ⟨K, hs, hu, hr, hk, hb⟩

end Essential
end

end SPR.General
