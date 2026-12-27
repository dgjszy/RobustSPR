import SPR.N8.Infinity.Exclusion
import SPR.N8.Comparison.Close
import SPR.N8.Upper566.Close
import SPR.N8.Lower445.Close
import SPR.N8.Enter12.Close
import SPR.N8.Raw11.Close
import SPR.General.Loss.StrictCorners

/-!
# Octic synthesis including both endpoint charts
-/

namespace SPR.N8

open Polynomial SPR.General

/-- If either parity is fixed, a single exact-degree numerator works at every frequency. -/
theorem fixedParity {K : Box 8} (hs : K.Stable)
    (h : (∀ j : Fin 8, j.val % 2 = 0 → K.lower j = K.upper j) ∨
      (∀ j : Fin 8, j.val % 2 = 1 → K.lower j = K.upper j)) :
    ∃ b : ℝ[X], b.natDegree = 8 ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  apply hasSPR_of_fixed_parity hs
  rcases h with he | ho
  · exact Or.inl fun j hj ↦ sub_eq_zero.mpr (he j hj).symm
  · exact Or.inr fun j hj ↦ sub_eq_zero.mpr (ho j hj).symm

/-- A nonzero weak numerator with zero constant gives strict synthesis on the same box. -/
theorem weakZero {K : Box 8} (hs : K.Stable) {f : ℝ[X]}
    (hn : f ≠ 0) (hd : f.natDegree ≤ 8) (hz : f.coeff 0 = 0)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w) :
    ∃ b : ℝ[X], b.natDegree = 8 ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w :=
  hasSPR_of_weak_zero hs hn hd hz hw

/-- Every proper subbox of a stable weakly feasible box has a single strict numerator. -/
theorem properSubbox {K J : Box 8} (hs : K.Stable) {f : ℝ[X]}
    (hn : f ≠ 0) (hd : f.natDegree ≤ 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    (hl : K.lower ≤ J.lower) (hu : J.upper ≤ K.upper) (hne : J ≠ K) :
    ∃ b : ℝ[X], b.natDegree = 8 ∧
      ∀ a, J.Contains a → ∀ w : ℝ, 0 < ratioRe a b w :=
  hasSPR_of_proper_subbox hs hn hd hw hl hu hne

/-- With a constant shared by all denominators, any nonzero lower-degree
weak solution yields an exact-degree strict solution on the original box. -/
theorem fixedConstantProper {K : Box 8} (hs : K.Stable) (he : K.lower 0 = K.upper 0)
    {f : ℝ[X]} (hn : f ≠ 0) (hd : f.natDegree < 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w) :
    ∃ b : ℝ[X], b.natDegree = 8 ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w :=
  hasSPR_of_fixed_constant_proper hs he hn hd hw

/-- Two nonzero weak solutions in distinct positive directions suffice on the same box. -/
theorem twoWeakDirections {K : Box 8} (hs : K.Stable)
    {f g : ℝ[X]} (hn : f ≠ 0) (hm : g ≠ 0) (hd : f.natDegree ≤ 8) (he : g.natDegree ≤ 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    (hv : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a g w)
    (hne : ∀ c : ℝ, 0 < c → g ≠ f * C c) :
    ∃ b : ℝ[X], b.natDegree = 8 ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w :=
  hasSPR_of_two_weak hs hn hm hd he hw hv hne

/-- On the given weakly feasible box, failure is equivalent to one of the direct
finite alternating tests on that same polynomial. This uses the full direct lists. -/
theorem weakFailureIff {K : Box 8} (hs : K.Stable) {f : ℝ[X]} (hn : f ≠ 0)
    (hd : f.natDegree ≤ 8) (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w) :
    (¬ K.HasSPR) ↔ ∃ k p q, DirectTest K f k p q := by
  refine ⟨fun hf ↦ direct_test_of_failure hs hf hn hd hw,?_⟩
  rintro ⟨k,p,q,h⟩
  exact h.failed hs

/-- Strictness on one actual corner suffices for a weak solution below degree
eight, and at degree eight it suffices to exclude one prescribed square. -/
theorem strictVertex {K : Box 8} (hs : K.Stable) {f : ℝ[X]} (hn : f ≠ 0)
    (hd : f.natDegree ≤ 8) (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    {e o : Bool} (h : ∀ w : ℝ, 0 < w → 0 < ratioRe (parityCorner K e o) f w)
    (hr : f.natDegree < 8 ∨ ¬ FourSquares K f true (e != o)) :
    ∃ b : ℝ[X], b.natDegree = 8 ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  by_contra hf
  obtain ⟨h₈,hq⟩ := forced_square hs hf hn hd hw h
  exact hr.elim (fun hlt ↦ hlt.ne h₈) (fun hnq ↦ hnq hq)


/-- Reduction of the unrestricted original failure to the remaining physical charts.
The lists are checked in N8.RemainingLists. The infinity cases are excluded below. -/
theorem octicFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      (W.chart = .negative ∧ W.cuts ∈ negativeCuts) ∨
      (W.chart = .infinity ∧ K.lower 0 < K.upper 0 ∧ W.cuts ∈ infinityCuts)) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ repeatedCuts ∧ u.BoundaryBranch) := by
  rcases full_failure_reduction hf with ⟨K,hk,W,h⟩ | ⟨K,hk,u,h⟩
  · rcases h.cuts with hn | ⟨he,hi⟩
    · exact Or.inl ⟨K,hk,W,Or.inl hn⟩
    · exact Or.inl ⟨K,hk,W,Or.inr ⟨he,W.constant_active he,hi⟩⟩
  · exact Or.inr ⟨K,hk,u,h.cuts,h⟩

/-- The exact octic proposition is equivalent to exclusion of the finite algebraic
systems. Their fields give band roots, polynomial identities and alternating
readings on ordinary vertices. Feasibility of the residual systems is open. -/
theorem octicFailureIff :
    (¬ SPR.General.P 8) ↔
      ∃ (K : Box 8) (b : ℝ[X]) (k : PhaseChart) (p q : ℕ),
        Nonempty (FiniteSystem K b k p q) := by
  refine ⟨exists_finite_system,?_⟩
  rintro ⟨K,b,k,p,q,⟨S⟩⟩ h
  exact S.failed (h K S.bands.stable)

/-- Only regular witnesses are needed for the original octic problem.
The repeated alternative retains the boundary data on its selected sequence. -/
theorem regularFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ negativeCuts) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ repeatedCuts ∧ u.BoundaryBranch) := by
  rcases octicFailureCases hf with ⟨K,hw,W,hn | ⟨he,_,hc⟩⟩ | hp
  · exact .inl ⟨K,hw,W,hn⟩
  · exact (no_infinity_witness hw W he hc).elim
  · exact .inr hp

/-- After both reversed chord tests, sixteen negative-first words and
seventeen positive-first repeated words remain in the two alternatives. -/
theorem chordFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Back.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ repeatedCuts ∧ u.BoundaryBranch) := by
  rcases regularFailureCases hf with ⟨K,hw,W,hn,hc⟩ | hp
  · exact .inl ⟨K,hw,W,hn,W.mem_back hn hc⟩
  · exact .inr hp

/-- The two physical readings of four central pairs remove the (0,9)
cut in both charts. The second alternative still retains its actual sequence. -/
theorem centralFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Central.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Central.positive ∧ u.BoundaryBranch) := by
  rcases chordFailureCases hf with ⟨K,hw,W,hn,hc⟩ | ⟨K,hw,u,hc,hb⟩
  · exact .inl ⟨K,hw,W,hn,Central.keep_negative W hn hc⟩
  · exact .inr ⟨K,hw,u,Central.keep_positive u hc,hb⟩

/-- After comparing the two quartic residuals, twelve negative-first cuts and
thirteen repeated positive-first cuts remain. The boundary data are preserved. -/
theorem twinFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Twin.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Twin.positive ∧ u.BoundaryBranch) := by
  rcases centralFailureCases hf with ⟨K,hw,W,hn,hc⟩ | ⟨K,hw,u,hc,hb⟩
  · exact .inl ⟨K,hw,W,hn,Twin.keep_negative W hn hc⟩
  · exact .inr ⟨K,hw,u,Twin.keep_positive u hc,hb⟩

/-- After the two-window comparison, ten negative-first cuts and eleven
repeated positive-first cuts remain, with the same sequence information. -/
theorem horizontalFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Horizontal.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Horizontal.positive ∧ u.BoundaryBranch) := by
  rcases twinFailureCases hf with ⟨K,hw,W,hn,hc⟩ | ⟨K,hw,u,hc,hb⟩
  · exact .inl ⟨K,hw,W,hn,Horizontal.keep_negative W hn hc⟩
  · exact .inr ⟨K,hw,u,Horizontal.keep_positive u hc,hb⟩

/-- The fourth-cell chord excludes one further negative-first cut.
There are nine negative-first and eleven repeated positive-first cuts. -/
theorem fourthFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Fourth.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Fourth.positive ∧ u.BoundaryBranch) := by
  rcases horizontalFailureCases hf with ⟨K,hw,W,hn,hc⟩ | ⟨K,hw,u,hc,hb⟩
  · exact .inl ⟨K,hw,W,hn,Fourth.keep_negative W hn hc⟩
  · exact .inr ⟨K,hw,u,Fourth.keep_positive u hc,hb⟩

/-- Both reversed 22334566 subwords are impossible. The remaining lists
contain seven negative-first cuts and eleven repeated positive-first cuts. -/
theorem verticalFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Vertical.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Vertical.positive ∧ u.BoundaryBranch) := by
  rcases fourthFailureCases hf with ⟨K,hw,W,hn,hc⟩ | ⟨K,hw,u,hc,hb⟩
  · exact .inl ⟨K,hw,W,hn,Vertical.keep_negative W hn hc⟩
  · exact .inr ⟨K,hw,u,Vertical.keep_positive u hc,hb⟩

/-- The two extensions of the three middle pairs exclude another six cuts.
Three negative-first and nine repeated positive-first cases remain. -/
theorem stackFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Stack.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Stack.positive ∧ u.BoundaryBranch) := by
  rcases verticalFailureCases hf with ⟨K,hw,W,hn,hc⟩ | ⟨K,hw,u,hc,hb⟩
  · exact .inl ⟨K,hw,W,hn,Stack.keep_negative W hn hc⟩
  · exact .inr ⟨K,hw,u,Stack.keep_positive u hc,hb⟩

/-- The common projection and its derivative comparison exclude the two
direct positive words with central cells 33, 44 and terminal cells 56. -/
theorem fiveFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Stack.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Five.positive ∧ u.BoundaryBranch) := by
  rcases stackFailureCases hf with hn | ⟨K,hw,u,hc,hb⟩
  · exact .inl hn
  · exact .inr ⟨K,hw,u,Five.keep_positive u hc,hb⟩

/-- Including the actual quartic even width on reversal excludes 123344567.
The two negative and seven recurrent positive cases retain their respective witnesses. -/
theorem tailFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Tail56.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Five.positive ∧ u.BoundaryBranch) := by
  rcases fiveFailureCases hf with ⟨K,hw,W,hn,hc⟩ | hp
  · exact .inl ⟨K,hw,W,hn,Tail56.keep_negative W hn hc⟩
  · exact .inr hp

/-- The initial pair eliminates 011334466. The negative list is unchanged. -/
theorem headFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Tail56.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Head11.positive ∧ u.BoundaryBranch) := by
  rcases tailFailureCases hf with hn | ⟨K,hw,u,hc,hb⟩
  · exact .inl hn
  · exact .inr ⟨K,hw,u,Head11.keep_positive u hc,hb⟩

/-- A second triple of double roots excludes 012334466 on the forward chart. -/
theorem tripleFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ Tail56.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Triple.directList ∧ u.BoundaryBranch) := by
  rcases headFailureCases hf with hn | ⟨K,hw,u,hc,hb⟩
  · exact .inl hn
  · exact .inr ⟨K,hw,u,Triple.keep_positive u hc,hb⟩

/-- Both late readings exclude 113344567 in the true reflected chart. -/
theorem quarticFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ QuarticCost.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Triple.directList ∧ u.BoundaryBranch) := by
  rcases tripleFailureCases hf with ⟨K,hw,W,hn,hc⟩ | hp
  · exact .inl ⟨K,hw,W,hn,QuarticCost.keep_negative W hn hc⟩
  · exact .inr hp

/-- The two late corners, read with the same physical slope, exclude the
direct cut pair (4,7). All remaining positive cases retain the boundary run. -/
theorem sharedFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts ∈ QuarticCost.negative) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧
      ∃ u : Shift.Run K, u.cuts ∈ Shared44.directList ∧ u.BoundaryBranch) := by
  rcases quarticFailureCases hf with hn | ⟨K,hw,u,hc,hu⟩
  · exact .inl hn
  · exact .inr ⟨K,hw,u,Shared44.keep_positive u hc,hu⟩

/-- The surviving reciprocal reading carries the same two physical residues
in the terminal square and at the two intermediate contacts. The direct
alternative retains the actual boundary run, before taking any limits. -/
theorem crossingFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts = (3,7) ∧
        ∃ B : Reverse567.Frame, Reverse567.Mapped W B ∧ ∃ w, Reverse567.Reduced B w) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ u : Shift.Run K,
      u.cuts ∈ [(2,6),(3,6),(4,6),(4,8)] ∧ u.BoundaryBranch) := by
  rcases sharedFailureCases hf with ⟨K,hw,W,hn,hc⟩ | ⟨K,hw,u,hc,hu⟩
  · have he := Reverse567.reduced W hn hc
    rw [QuarticCost.lists.1,List.mem_singleton] at hc
    exact .inl ⟨K,hw,W,hn,hc,he⟩
  · rw [Shared44.lists] at hc
    exact .inr ⟨K,hw,u,hc,hu⟩

/-- A five-case finite equivalence for failure of the unrestricted octic
problem. The chosen system can be on a different box from the initial failure.
The reverse implication needs only the actual alternating readings. -/
theorem fiveSystemIff :
    (¬ SPR.General.P 8) ↔
      ∃ (K : Box 8) (b : ℝ[X]) (k : PhaseChart) (p q : ℕ),
        ((k = .negative ∧ (p,q) = (3,7)) ∨
         (k = .positive ∧ (p,q) ∈ [(2,6),(3,6),(4,6),(4,8)])) ∧
        Nonempty (FiniteSystem K b k p q) := by
  constructor
  · intro hf
    rcases crossingFailureCases hf with ⟨K,hw,W,hn,hc,_⟩ | ⟨K,hw,u,hc,_⟩
    · have hh : W.cuts ∈ negativeCuts := hc.symm ▸ Reverse567.old.1
      exact ⟨K,W.poly,W.chart,W.left,W.right,.inl ⟨hn,hc⟩,
        ⟨FiniteSystem.of_witness W hw (.inl ⟨hn,hh⟩)⟩⟩
    · let W := (u.s 0).witness
      have hm : W.cuts ∈ [(2,6),(3,6),(4,6),(4,8)] := by
        rw [show W.cuts = u.cuts from u.repeated 0]
        exact hc
      have hr := Reverse567.old.2 _ hm
      exact ⟨_,W.poly,W.chart,W.left,W.right,.inr ⟨u.chart 0,hm⟩,
        ⟨FiniteSystem.of_witness W ((u.s 0).full hw) (.inr (.inr ⟨u.chart 0,hr⟩))⟩⟩
  · rintro ⟨K,b,k,p,q,_,⟨S⟩⟩ h
    exact S.failed (h K S.bands.stable)

/-- Along the negative branch, all admissible middle slopes satisfy (241)
at one fixed terminal distance. The pivot, scale and residue pair come
from the same witness. The direct branch retains its actual boundary run. -/
theorem envelopeFailureCases (hf : ¬ SPR.General.P 8) :
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ W : Witness K,
      W.chart = .negative ∧ W.cuts = (3,7) ∧
      ∃ B : Reverse567.Frame, Reverse567.Mapped W B ∧ ∃ w, Reverse567.Reduced B w ∧
        (Envelope.read B w).Valid ∧ 0 < Envelope.tail B w ∧
        ∀ y, Envelope.Scene.Valid.Offered (Envelope.read B w) y →
          ((Envelope.read B w).shape (Envelope.tail B w) y).Feasible) ∨
    (∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ u : Shift.Run K,
      u.cuts ∈ [(2,6),(3,6),(4,6),(4,8)] ∧ u.BoundaryBranch) := by
  rcases crossingFailureCases hf with ⟨K,hk,W,hw,hc,B,hm,w,F⟩ | h
  · exact .inl ⟨K,hk,W,hw,hc,B,hm,w,F,Envelope.necessary F⟩
  · exact .inr h

/-- Only four positive boundary runs can survive. The single negative
alternative is impossible by the crossing and the seven closed comparisons. -/
theorem fourFailureCases (hf : ¬ SPR.General.P 8) :
    ∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ u : Shift.Run K,
      u.cuts ∈ [(2,6),(3,6),(4,6),(4,8)] ∧ u.BoundaryBranch := by
  rcases crossingFailureCases hf with ⟨_, _, _, _, _, _, _, _, h⟩ | h
  · exact False.elim (Comparison.noReverse h)
  · exact h

/-- An exact finite equivalence. The four index pairs here all use the
positive chart. The starting box may differ from the finite witness box. -/
theorem fourSystemIff :
    (¬ SPR.General.P 8) ↔
      ∃ (K : Box 8) (b : ℝ[X]) (p q : ℕ), (p,q) ∈ [(2,6),(3,6),(4,6),(4,8)] ∧
        Nonempty (FiniteSystem K b .positive p q) := by
  constructor
  · intro hf
    obtain ⟨K, hw, u, hc, _⟩ := fourFailureCases hf
    let W := (u.s 0).witness
    have hm : W.cuts ∈ [(2,6),(3,6),(4,6),(4,8)] := by
      rw [show W.cuts = u.cuts from u.repeated 0]
      exact hc
    have hr := Reverse567.old.2 _ hm
    refine ⟨(u.s 0).source, W.poly, W.left, W.right, hm, ?_⟩
    have he : W.chart = .positive := u.chart 0
    rw [← he]
    exact ⟨FiniteSystem.of_witness W ((u.s 0).full hw) (.inr (.inr ⟨he, hr⟩))⟩
  · rintro ⟨K, b, p, q, _, ⟨S⟩⟩ h
    exact S.failed (h K S.bands.stable)

/-- The first witness of a positive run already suffices to exclude
011234566. No boundary or generic-position hypothesis is added here. -/
theorem threeFailureCases (hf : ¬ SPR.General.P 8) :
    ∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ u : Shift.Run K,
      u.cuts ∈ [(2,6),(3,6),(4,8)] ∧ u.BoundaryBranch := by
  obtain ⟨K, hw, u, hc, hh⟩ := fourFailureCases hf
  have hn : u.cuts ≠ (4,6) := fun he =>
    Upper566.noDirect (u.s 0).witness (u.chart 0) ((u.repeated 0).trans he)
  exact ⟨K, hw, u, by simpa only [List.mem_cons, hn, false_or] using hc, hh⟩

/-- Equivalence with a finite positive system having one of the
three remaining pairs. -/
theorem threeSystemIff :
    (¬ SPR.General.P 8) ↔
      ∃ (K : Box 8) (b : ℝ[X]) (p q : ℕ), (p,q) ∈ [(2,6),(3,6),(4,8)] ∧
        Nonempty (FiniteSystem K b .positive p q) := by
  constructor
  · intro hf
    obtain ⟨K, hw, u, hc, _⟩ := threeFailureCases hf
    let W := (u.s 0).witness
    have hm : W.cuts ∈ [(2,6),(3,6),(4,8)] := by
      rw [show W.cuts = u.cuts from u.repeated 0]
      exact hc
    have hm' : W.cuts ∈ [(2,6),(3,6),(4,6),(4,8)] := by
      simp only [List.mem_cons] at hm ⊢
      tauto
    have hr := Reverse567.old.2 _ hm'
    refine ⟨(u.s 0).source, W.poly, W.left, W.right, hm, ?_⟩
    have he : W.chart = .positive := u.chart 0
    rw [← he]
    exact ⟨FiniteSystem.of_witness W ((u.s 0).full hw) (.inr (.inr ⟨he, hr⟩))⟩
  · rintro ⟨K, b, p, q, _, ⟨S⟩⟩ h
    exact S.failed (h K S.bands.stable)

/-- After exclusion of 011234456 on a repeated sequence the last two
possibilities are 012334566 and 011334566, on their original boundary branch. -/
theorem twoFailureCases (hf : ¬ SPR.General.P 8) :
    ∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ u : Shift.Run K,
      u.cuts ∈ [(2,6),(3,6)] ∧ u.BoundaryBranch := by
  obtain ⟨K, hw, u, hc, hh⟩ := threeFailureCases hf
  have hn : u.cuts ≠ (4,8) := Lower445.noRun u
  refine ⟨K, hw, u, ?_, hh⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  tauto

/-- The positive systems on these two words are a complete test for failure. -/
theorem twoSystemIff :
    (¬ SPR.General.P 8) ↔
      ∃ (K : Box 8) (b : ℝ[X]) (p q : ℕ), (p,q) ∈ [(2,6),(3,6)] ∧
        Nonempty (FiniteSystem K b .positive p q) := by
  constructor
  · intro hf
    obtain ⟨K, hw, u, hc, _⟩ := twoFailureCases hf
    let W := (u.s 0).witness
    have hm : W.cuts ∈ [(2,6),(3,6)] := by
      rw [show W.cuts = u.cuts from u.repeated 0]
      exact hc
    have hm' : W.cuts ∈ [(2,6),(3,6),(4,6),(4,8)] := by
      simp only [List.mem_cons] at hm ⊢
      tauto
    have hr := Reverse567.old.2 _ hm'
    refine ⟨(u.s 0).source, W.poly, W.left, W.right, hm, ?_⟩
    have he : W.chart = .positive := u.chart 0
    rw [← he]
    exact ⟨FiniteSystem.of_witness W ((u.s 0).full hw) (.inr (.inr ⟨he, hr⟩))⟩
  · rintro ⟨K, b, p, q, _, ⟨S⟩⟩ h
    exact S.failed (h K S.bands.stable)

/-- A failure of the octic statement can now use only the repeated word
011334566 with its original boundary condition. -/
theorem oneFailureCase (hf : ¬ SPR.General.P 8) :
    ∃ K : Box 8, (∀ j, K.lower j < K.upper j) ∧ ∃ u : Shift.Run K,
      u.cuts = (3, 6) ∧ u.BoundaryBranch := by
  obtain ⟨K, hw, u, hc, hh⟩ := twoFailureCases hf
  have hn : u.cuts ≠ (2, 6) := Data33.no012 u hh
  refine ⟨K, hw, u, ?_, hh⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  exact hc.resolve_left hn

/-- The single remaining positive system is equivalent to failure. -/
theorem oneSystemIff :
    (¬ SPR.General.P 8) ↔
      ∃ (K : Box 8) (b : ℝ[X]), Nonempty (FiniteSystem K b .positive 3 6) := by
  constructor
  · intro hf
    obtain ⟨K, hw, u, hc, _⟩ := oneFailureCase hf
    let W := (u.s 0).witness
    have hm : W.cuts = (3, 6) := (u.repeated 0).trans hc
    have hm' : W.cuts ∈ [(2,6),(3,6),(4,6),(4,8)] := by simp [hm]
    have hr := Reverse567.old.2 _ hm'
    have he : W.chart = .positive := u.chart 0
    have h := FiniteSystem.of_witness W ((u.s 0).full hw) (.inr (.inr ⟨he, hr⟩))
    have hl : W.left = 3 := congrArg Prod.fst hm
    have hx : W.right = 6 := congrArg Prod.snd hm
    rw [he, hl, hx] at h
    exact ⟨_, _, ⟨h⟩⟩
  · rintro ⟨K, b, ⟨S⟩⟩ h
    exact S.failed (h K S.bands.stable)

/-- The original eight-dimensional independent coefficient box theorem.
`SPR.General.P` in `SPR.General.Boxes` allows degenerate intervals. One real
numerator of exact degree eight works for the entire stable box at every
real frequency, including zero. -/
theorem robustSPR : SPR.General.P 8 := by
  by_contra hf
  obtain ⟨_, _, u, hc, hb⟩ := oneFailureCase hf
  exact Data33.no011 u hb hc

end SPR.N8
