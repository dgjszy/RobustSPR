import SPR.General.Loss.StrictCorners
import SPR.N9.Words.Counts
import SPR.N9.Pencil.Interpolation
import SPR.N9.Secant.Uniform
import SPR.N9.CommonCubic.Bridge
import SPR.N9.Span45.Eight
import SPR.N9.PinCone.Six
import SPR.N9.FifthTail.Charts
import SPR.N9.LastNorm.Physical
import SPR.N9.Beyond.Pole
import SPR.N9.FourthRadius.Physical
import SPR.N9.InsideLine.Tangent
import SPR.N9.Plane.Joint
import SPR.N9.CutPrice.Physical
import SPR.N9.CrossedPrice.Screen
import SPR.N9.BodyTangent.Physical
import SPR.N9.FifthSlope.Physical
import SPR.N9.LineDual.Physical
import SPR.N9.RetainPole.Physical
import SPR.N9.ArcRadius.Physical
import SPR.N9.LastWindow.Physical
import SPR.N9.CarrierGap.Physical
import SPR.N9.PairedCarrier.Physical
import SPR.N9.StaticEnd.Poles
import SPR.N9.Cofactors.Physical
import SPR.N9.SingleSpread.Compensate
import SPR.N9.SingleTangent.Square
import SPR.N9.FreeEndgame.Inventory

/-!
# Nonic synthesis and successive reductions of a first loss
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss

variable {K J : Box 9} {f g : ℝ[X]}

/-- All singleton intervals of either parity suffice for strict synthesis,
even if the intervals of the other parity are unrestricted. -/
theorem fixedParity (hs : K.Stable)
    (h : (∀ j : Fin 9, j.val % 2 = 0 → K.lower j = K.upper j) ∨
      (∀ j : Fin 9, j.val % 2 = 1 → K.lower j = K.upper j)) : K.HasSPR := by
  by_contra hf
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := active_of_failure (by decide) hs hf
  rcases h with he | ho
  · exact hi'.ne (he i hi)
  · exact hj'.ne (ho j hj)

/-- A single weak direction on the outer box gives a strict nonic numerator
on any proper subbox, including a subbox cut on just one side. -/
theorem properSubbox (hs : K.Stable) (hn : f ≠ 0) (hd : f.natDegree ≤ 9)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    (hl : K.lower ≤ J.lower) (hu : J.upper ≤ K.upper) (hne : J ≠ K) : J.HasSPR :=
  hasSPR_of_proper_subbox (by decide) hs hn hd hw hl hu hne

/-- Two distinct weak directions suffice on the original box. -/
theorem twoWeakDirections (hs : K.Stable) (hn : f ≠ 0) (hm : g ≠ 0)
    (hd : f.natDegree ≤ 9) (he : g.natDegree ≤ 9)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    (hv : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a g w)
    (hne : ∀ c : ℝ, 0 < c → g ≠ f * C c) : K.HasSPR :=
  hasSPR_of_two_weak (by decide) hs hn hm hd he hw hv hne

/-- Only two corners need strict positivity at positive frequencies
when the same numerator is weak on the whole box. -/
theorem twoStrictCorners (hs : K.Stable) (hn : f ≠ 0) (hd : f.natDegree ≤ 9)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    {u v : Bool × Bool} (hne : u ≠ v)
    (hu : StrictCorner K f u) (hv : StrictCorner K f v) : K.HasSPR :=
  hasSPR_of_two_strict_corners (by decide) hs hn hd hw hne hu hv

/-- The initial cut table is exact for a given nonzero weak solution.
No perturbation of the box or of that solution occurs. -/
theorem weakFailureIff (hs : K.Stable) (hn : f ≠ 0) (hd : f.natDegree ≤ 9)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w) :
    ¬ K.HasSPR ↔ ∃ d ∈ initial, Nonempty (Realization K f d) := by
  rw [same_box_iff hs hn hd hw]
  constructor
  · rintro ⟨d,⟨R⟩⟩
    exact ⟨d,mem_initial.mpr R.accepted,⟨R⟩⟩
  · rintro ⟨d,_,h⟩
    exact ⟨d,h⟩

/-- Global failure is equivalent to an actual ten-row realization of one
of the 200 initial candidates. The left side allows degenerate intervals. -/
theorem initialFailureIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ initial ∧ Nonempty (Realization J b d) :=
  initial_iff

/-- Physical failure on a prescribed box with a given weak numerator.
All four exclusions preserve that box, its rows, and the numerator. -/
theorem weakAfterChordsIff (hs : K.Stable) (hn : f ≠ 0) (hd : f.natDegree ≤ 9)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w) :
    ¬ K.HasSPR ↔ ∃ d ∈ Mirror.exclusion.remaining, Nonempty (Realization K f d) :=
  Mirror.exclusion.local_iff hs hn hd hw

/-- After the four chord tests the full nonic problem has 129 cases. -/
theorem afterChordsIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Mirror.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Mirror.exclusion.global_iff

/-- Both missing endpoint coefficients in a nonzero weak numerator
are enough for strict synthesis on the given nonic box. -/
theorem doubleEndpoint (hs : K.Stable) (hn : f ≠ 0) (hd : f.natDegree ≤ 9)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    (hz : f.coeff 0 = 0) (ht : f.coeff 9 = 0) : K.HasSPR :=
  Windows.strict hs hn hd hw hz ht

/-- The nonic obstruction list after emptying the double-end chart. -/
theorem afterEndpointsIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Windows.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Windows.exclusion.global_iff

/-- The exact obstruction list after both central and exterior chord tests. -/
theorem afterExteriorIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Outside.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Outside.exclusion.global_iff

/-- Nonic failure after the two orientations of the shifted head. -/
theorem afterHeadIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Head.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Head.exclusion.global_iff

/-- The two regular orientations of three successive pairs leave 105 cases. -/
theorem afterCrownIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Crown.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Crown.exclusion.global_iff

/-- Four actual cuts on the other corner leave 101 candidates in all charts. -/
theorem afterPair55Iff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Pair55.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Pair55.exclusion.global_iff

/-- Four regular charts excluded by two secants of the same quartic width. -/
theorem afterDoubleFourIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ DoubleFour.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  DoubleFour.exclusion.global_iff

/-- The two single-end double-four exclusions leave at most 95 physical patterns. -/
theorem afterShortIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Short.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Short.exclusion.global_iff

/-- The single-end and regular comparisons leave 79 patterns from the same physical rows. -/
theorem afterArcIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Arc.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Arc.exclusion.global_iff

/-- The two physical orientations of the single-end 11223455 obstruction leave 77 patterns. -/
theorem afterPrismIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Prism.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Prism.exclusion.global_iff

/-- The shifted six contacts and the two changes of edge leave 75 patterns. -/
theorem afterSpanIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Span.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Span.exclusion.global_iff

/-- The two opposite four-cut spectra and the terminal reading leave seventy-four cases. -/
theorem afterDiagonalIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Diagonal.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Diagonal.exclusion.global_iff

/-- The two physical low-pole substitutions leave seventy-three cases. -/
theorem afterRelayIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Relay.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Relay.exclusion.global_iff

/-- Compare the two cubic readings in both opposite saturated patterns. -/
theorem afterOpposedIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Opposed.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Opposed.exclusion.global_iff

/-- The two-window test with both nonic residual linear factors leaves 69 possibilities. -/
theorem afterRoofIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Roof.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Roof.exclusion.global_iff

/-- The suffix 778 with the true monic odd axis leaves 62 possibilities. -/
theorem afterReturnIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Return.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Return.exclusion.global_iff

/-- On the entire open translation interval the retained even fraction
at first loss is strictly between zero and one. Its orientation is positive. -/
theorem translatedLayer {d : Pattern} (R : Realization K f d) (hp : d.chart = .positive)
    {c : ℝ} (hc : 0 < c) (hl : c < Transport.start R.ref) :
    ∃ r : ℝ, ∃ hr : 0 < r, r < 1 ∧ ∃ (b : ℝ[X]) (p : Pattern),
      p ∈ Return.exclusion.remaining ∧ p.chart = .positive ∧
      Nonempty (Realization (Transport.box K hc.le hr.le) b p) :=
  Transport.layer Return.exclusion R hp hc hl

/-- A failure has a surviving physical word. For the sixteen positive
words reaching both outer cells a divided model is required as well. -/
theorem afterLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Return.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Return.exclusion

/-- If the other patterns are impossible, a failure supplies the exact static
data of 0123355678. Further contacts and higher multiplicities are allowed. -/
theorem lastWordModel (hf : ¬ SPR.General.P 9)
    (ho : ∀ d ∈ Return.exclusion.remaining, d ≠ Limit.last → ¬ Limit.Witness d) :
    Nonempty (Limit.Model Limit.last) :=
  Limit.last_model Return.exclusion hf ho

/-- One lower bound applies simultaneously to the two middle readings of
the physical 0123355678 face. This theorem does not rule out that face. -/
theorem lastWordGain (M : Limit.Model Limit.last) :
    17/12 < (Split.tracks M).threshold ∧
    (Split.tracks M).threshold < (Split.tracks M).amount (M.t 2) ∧
    (Split.tracks M).threshold < (Split.tracks M).amount (M.t 3) :=
  Split.together M

/-- At the last word the four reciprocal rows always use one common
positive lower bound. The extremal residual is attained by a physical row. -/
theorem lastWordPrice (M : Limit.Model Limit.last) :
    (Pencil.frame M).Reads (Pencil.price M) ∧
      ∃ i : Fin 10, ∃ hi : 6 ≤ i,
        Pencil.Middle.inverseMax M = Pencil.Middle.quot M (Pencil.row M i hi) ∧
        ∀ j : Fin 10, ∀ hj : 6 ≤ j,
          Pencil.Middle.inverseMax M ≤ Pencil.Middle.quot M (Pencil.row M j hj) :=
  ⟨Pencil.raw M, Pencil.Middle.attain M⟩

/-- Both middle contacts pay the same strict gain after cancellation of
the five common factors. The conclusion is necessary on the static face. -/
theorem lastWordCoupled (M : Limit.Model Limit.last) :
    0 < Pencil.Middle.inverseMax M ∧
    Pencil.Middle.inverseMax M * (17/12) < Pencil.Middle.cost M ∧
    Pencil.Middle.third M (M.t 2) ∧ Pencil.Middle.fourth M (M.t 3) :=
  Pencil.Middle.both M

/-- From a single model, the fifth reciprocal reading is strictly higher than
the minimum. Every extremal row gives the strict secant bounds in (1919). -/
theorem lastWordSecant (M : Limit.Model Limit.last) :
    Pencil.Middle.inverseMax M < Pencil.Middle.quot M (Descent.fifthRow M) ∧
    ∃ p : Secant.Peak M, (Secant.low M).floor < p.coreCut ∧
      p.coreCut < p.fullCut ∧ p.fullCut < Pencil.Middle.inverseMax M :=
  ⟨Descent.drop M, (Secant.exists_peak M).elim fun p => ⟨p, p.chain.2⟩⟩

/-- The fifth row and the first of the four remaining positions produce a
strict lower bound with no extremal index. -/
theorem lastWordSecantReserve (M : Limit.Model Limit.last) :
    (Secant.low M).floor < Secant.threshold M ∧
    Secant.threshold M < Pencil.Middle.inverseMax M ∧
    Secant.threshold M * (17 / 12) < Pencil.Middle.cost M :=
  Secant.reserve M

/-- The common seven interior readings remove eight single-end configurations. -/
theorem afterShoulderIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Shoulder.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Shoulder.exclusion.global_iff

/-- Retain the divided witness on charts reaching both outer cells. -/
theorem afterShoulderLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Shoulder.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Shoulder.exclusion

/-- After treating both orientations of the terminal 56 pattern, 50 charts remain. -/
theorem afterLaurentIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Laurent.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Laurent.exclusion.global_iff

/-- Preserve the static witnesses on the remaining spanning charts. -/
theorem afterLaurentLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Laurent.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Laurent.exclusion

/-- Both shifted charts with the initial doublet are excluded. There are 48 charts left. -/
theorem afterInitialIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Initial.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Initial.exclusion.global_iff

/-- Preserve the static witnesses on the remaining spanning charts. -/
theorem afterInitialLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Initial.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Initial.exclusion

/-- After the two upper triple contacts, 46 nonic charts remain. -/
theorem afterTridentIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Trident.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Trident.exclusion.global_iff

/-- Preserve the static witnesses on the remaining spanning charts. -/
theorem afterTridentLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Trident.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Trident.exclusion

/-- The inverse seven-row contradiction leaves 44 charts. -/
theorem afterAnchorIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Anchor.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Anchor.exclusion.global_iff

/-- Preserve the static witnesses on the remaining spanning charts. -/
theorem afterAnchorLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Anchor.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Anchor.exclusion

/-- After excluding the four internal pairs 22 33 55 66, 43 charts remain. -/
theorem afterCrossIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Cross.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Cross.exclusion.global_iff

/-- Preserve the static witnesses on the remaining spanning charts. -/
theorem afterCrossLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Cross.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Cross.exclusion

/-- The seven actual pins leave 41 possible charts. -/
theorem afterSevenIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Seven.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Seven.exclusion.global_iff

/-- Preserve the static witnesses on the remaining spanning charts. -/
theorem afterSevenLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Seven.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Seven.exclusion

/-- Both directions of the two unlike tail contacts leave 37 nonic charts. -/
theorem afterQuartetIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Quartet.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Quartet.exclusion.global_iff

/-- Preserve the static witnesses on the remaining spanning charts. -/
theorem afterQuartetLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Quartet.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Quartet.exclusion

/-- After excluding both readings of seven shared marks, 33 charts remain. -/
theorem afterMinorIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Minor.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Minor.exclusion.global_iff

/-- Preserve the static witnesses on the remaining spanning charts. -/
theorem afterMinorLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Minor.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Minor.exclusion

/-- The same two middle marks remove the self-reciprocal negative chart. 32 patterns remain. -/
theorem afterNarrowIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Narrow.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Narrow.exclusion.global_iff

/-- Preserve the static witnesses on the remaining spanning charts. -/
theorem afterNarrowLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Narrow.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Narrow.exclusion

/-- The two actual prices and the upper even square leave thirty physical patterns. -/
theorem afterBeamIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Beam.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Beam.exclusion.global_iff

/-- Preserve the static witnesses on the remaining spanning charts. -/
theorem afterBeamLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Beam.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Beam.exclusion

/-- The thirty remaining cases still have their original physical realization.
Each regular negative case also has the oriented cubic data on that same box. -/
theorem afterBendIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Beam.exclusion.remaining ∧
        ∃ R : Realization J b d, Bend.Evidence R :=
  Bend.criterion

/-- After the strict cubic comparison, the original realization is retained. -/
theorem afterMiddleIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Middle.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Middle.exclusion.global_iff

theorem afterMiddleLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Middle.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Middle.exclusion

/-- The regular negative chart is exhausted, with no assumption on widths of the input box. -/
theorem afterSixBoxIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ SixBox.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  SixBox.exclusion.global_iff

theorem afterSixBoxLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ SixBox.exclusion.remaining, Limit.Witness d :=
  Limit.criterion SixBox.exclusion

/-- Reduction after the two endpoint charts with the same Laurent comparison. -/
theorem afterPaneIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Pane.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Pane.exclusion.global_iff

theorem afterPaneLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Pane.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Pane.exclusion

/-- Reduction after the terminal double pairs in both physical orientations. -/
theorem afterTerminalIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Terminal.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Terminal.exclusion.global_iff

theorem afterTerminalLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Terminal.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Terminal.exclusion

/-- Reduction after the direct regular pair with a cubic odd width. -/
theorem afterLongPairIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ LongPair.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  LongPair.exclusion.global_iff

theorem afterLongPairLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ LongPair.exclusion.remaining, Limit.Witness d :=
  Limit.criterion LongPair.exclusion

/-- 排除正读双六与同一尾峰给出的余二次后，原命题的否定恰有以下实现。 -/
theorem afterCodaIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Coda.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Coda.exclusion.global_iff

theorem afterCodaLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Coda.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Coda.exclusion

/-- The sixteen-root comparison with a moved pole includes the real reciprocal chart. -/
theorem afterDelayedIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Delayed.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Delayed.exclusion.global_iff

theorem afterDelayedLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Delayed.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Delayed.exclusion

/-- Four-window comparison for the later opening in the original and shifted charts. -/
theorem afterGatewayIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ Gateway.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  Gateway.exclusion.global_iff

theorem afterGatewayLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ Gateway.exclusion.remaining, Limit.Witness d :=
  Limit.criterion Gateway.exclusion

/-- The first pattern removed after limiting selection is the reversed upper pair. -/
theorem afterEndPairLimitIff :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ EndPair.remaining, Limit.Witness d :=
  EndPair.criterion

/-- Exact nine-degree synthesis, including nonzero end coefficients, is equivalent
to excluding all the remaining limit witnesses. Full width is not required here. -/
theorem synthesisIffNoRemainingWitness :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ∀ d ∈ EndPair.remaining, ¬ Limit.Witness d := by
  constructor
  · intro h d hd hw
    apply (EndPair.criterion.mpr ⟨d,hd,hw⟩)
    intro K hs
    obtain ⟨b,hb,_,hr⟩ := h K hs
    exact ⟨b,hb,hr⟩
  intro h K hs
  have hp : SPR.General.P 9 := by
    by_contra hf
    obtain ⟨d,hd,hw⟩ := EndPair.criterion.mp hf
    exact h d hd hw
  obtain ⟨b,hb,h₀,h₉,hr⟩ :=
    Box.exists_numerator_of_strictRows hs (Box.strictRows_of_hasSPR hs (hp K hs))
  exact ⟨b,hb,(mul_pos h₀ h₉).ne',hr⟩

/-- Joint transport on the zero-end and the actual reciprocal charts. -/
theorem afterBothValuesIff :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ BothValues.exclusion.remaining ∧
        Nonempty (Realization J b d) :=
  BothValues.exclusion.global_iff

/-- Exact nine-degree synthesis, including nonzero end coefficients, is equivalent
to excluding the witnesses after both price tests. Full width is not required here. -/
theorem synthesisIffAfterBothValues :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ∀ d ∈ BothValues.remaining, ¬ Limit.Witness d := by
  constructor
  · intro h d hd hw
    apply (BothValues.criterion.mpr ⟨d,hd,hw⟩)
    intro K hs
    obtain ⟨b,hb,_,hr⟩ := h K hs
    exact ⟨b,hb,hr⟩
  intro h K hs
  have hp : SPR.General.P 9 := by
    by_contra hf
    obtain ⟨d,hd,hw⟩ := BothValues.criterion.mp hf
    exact h d hd hw
  obtain ⟨b,hb,h₀,h₉,hr⟩ :=
    Box.exists_numerator_of_strictRows hs (Box.strictRows_of_hasSPR hs (hp K hs))
  exact ⟨b,hb,(mul_pos h₀ h₉).ne',hr⟩

/-- Exact synthesis after excluding both readings of the doubled sixth band. -/
theorem synthesisIffAfterFinish66 :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ∀ d ∈ Finish66.remaining, ¬ Limit.Witness d := by
  constructor
  · intro h d hd hw
    apply (Finish66.criterion.mpr ⟨d,hd,hw⟩)
    intro K hs
    obtain ⟨b,hb,_,hr⟩ := h K hs
    exact ⟨b,hb,hr⟩
  intro h K hs
  have hp : SPR.General.P 9 := by
    by_contra hf
    obtain ⟨d,hd,hw⟩ := Finish66.criterion.mp hf
    exact h d hd hw
  obtain ⟨b,hb,h₀,h₉,hr⟩ :=
    Box.exists_numerator_of_strictRows hs (Box.strictRows_of_hasSPR hs (hp K hs))
  exact ⟨b,hb,(mul_pos h₀ h₉).ne',hr⟩

/-- Exact synthesis after passing the common pole estimate to the full-degree limit. -/
theorem synthesisIffAfterCrossing :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ∀ d ∈ Crossing.remaining, ¬ Trim.Witness d := by
  constructor
  · intro h d hd hw
    apply (Crossing.criterion.mpr ⟨d,hd,hw⟩)
    intro K hs
    obtain ⟨b,hb,_,hr⟩ := h K hs
    exact ⟨b,hb,hr⟩
  intro h K hs
  have hp : SPR.General.P 9 := by
    by_contra hf
    obtain ⟨d,hd,hw⟩ := Crossing.criterion.mp hf
    exact h d hd hw
  obtain ⟨b,hb,h₀,h₉,hr⟩ :=
    Box.exists_numerator_of_strictRows hs (Box.strictRows_of_hasSPR hs (hp K hs))
  exact ⟨b,hb,(mul_pos h₀ h₉).ne',hr⟩

/-- Two interpolated readings suffice for the new direct exclusion. Seven candidates remain. -/
theorem synthesisIffAfterCoupled :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ∀ d ∈ Coupled.remaining, ¬ Trim.Witness d := by
  constructor
  · intro h d hd hw
    apply (Coupled.criterion.mpr ⟨d,hd,hw⟩)
    intro K hs
    obtain ⟨b,hb,_,hr⟩ := h K hs
    exact ⟨b,hb,hr⟩
  intro h K hs
  have hp : SPR.General.P 9 := by
    by_contra hf
    obtain ⟨d,hd,hw⟩ := Coupled.criterion.mp hf
    exact h d hd hw
  obtain ⟨b,hb,h₀,h₉,hr⟩ :=
    Box.exists_numerator_of_strictRows hs (Box.strictRows_of_hasSPR hs (hp K hs))
  exact ⟨b,hb,(mul_pos h₀ h₉).ne',hr⟩

/-- The reciprocal exchange leaves six exact candidates in the original problem. -/
theorem synthesisIffAfterTwinSlide :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ∀ d ∈ TwinSlide.remaining, ¬ Trim.Witness d := by
  constructor
  · intro h d hd hw
    apply (TwinSlide.criterion.mpr ⟨d,hd,hw⟩)
    intro K hs
    obtain ⟨b,hb,_,hr⟩ := h K hs
    exact ⟨b,hb,hr⟩
  intro h K hs
  have hp : SPR.General.P 9 := by
    by_contra hf
    obtain ⟨d,hd,hw⟩ := TwinSlide.criterion.mp hf
    exact h d hd hw
  obtain ⟨b,hb,h₀,h₉,hr⟩ :=
    Box.exists_numerator_of_strictRows hs (Box.strictRows_of_hasSPR hs (hp K hs))
  exact ⟨b,hb,(mul_pos h₀ h₉).ne',hr⟩

/-- Five remaining candidates after the joint third-root price and upper pole comparison. -/
theorem synthesisIffAfterLastSeven :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ∀ d ∈ LastSeven.remaining, ¬ Trim.Witness d := by
  constructor
  · intro h d hd hw
    apply (LastSeven.criterion.mpr ⟨d,hd,hw⟩)
    intro K hs
    obtain ⟨b,hb,_,hr⟩ := h K hs
    exact ⟨b,hb,hr⟩
  intro h K hs
  have hp : SPR.General.P 9 := by
    by_contra hf
    obtain ⟨d,hd,hw⟩ := LastSeven.criterion.mp hf
    exact h d hd hw
  obtain ⟨b,hb,h₀,h₉,hr⟩ :=
    Box.exists_numerator_of_strictRows hs (Box.strictRows_of_hasSPR hs (hp K hs))
  exact ⟨b,hb,(mul_pos h₀ h₉).ne',hr⟩

/-- Exact three-family criterion. Both one-ended families may be restricted to
full-width realizations. The original synthesis assertion still allows singleton
intervals. The regular branch retains a full selected run. -/
theorem synthesisIffThreeFamilies :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ¬ Trim.Realized Limit.last ∧ ¬ FinalFive.Actual FinalFive.atSingle ∧
      ¬ FinalFive.Actual FinalFive.atFree := by
  constructor
  · intro h
    have hp : SPR.General.P 9 := by
      intro K hs
      obtain ⟨b,hb,_,hr⟩ := h K hs
      exact ⟨b,hb,hr⟩
    exact ⟨fun h => FinalFive.trichotomy.mpr (.inl h) hp,
      fun h => FinalFive.trichotomy.mpr (.inr (.inl h)) hp,
      fun h => FinalFive.trichotomy.mpr (.inr (.inr h)) hp⟩
  rintro ⟨hl,hs,hf⟩ K hk
  have hp : SPR.General.P 9 := by
    by_contra hn
    exact (FinalFive.trichotomy.mp hn).elim hl (fun h => h.elim hs hf)
  obtain ⟨b,hb,h₀,h₉,hr⟩ :=
    Box.exists_numerator_of_strictRows hk (Box.strictRows_of_hasSPR hk (hp K hk))
  exact ⟨b,hb,(mul_pos h₀ h₉).ne',hr⟩

/-- After excluding every regular selected run, only actual one-ended witnesses
remain. The full-width condition on those witnesses does not restrict the boxes
in the synthesis assertion. -/
theorem synthesisIffOneEnded :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ¬ FinalFive.Actual FinalFive.atSingle ∧ ¬ FinalFive.Actual FinalFive.atFree := by
  rw [synthesisIffThreeFamilies]
  exact ⟨fun h => h.2, fun h => ⟨WindowProof.regular,h⟩⟩

/-- For synthesis on the full class of monic nonic boxes it suffices, and is
necessary, to exclude the last pair of physical endpoint orientations. -/
theorem synthesisIffFree :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ¬ FinalFive.Actual FinalFive.atFree := by
  rw [synthesisIffOneEnded]
  exact ⟨fun h => h.2, fun h => ⟨SingleLate.single,h⟩⟩

/-- A finite alternative involving only interlaced quartic endpoints, an
arbitrary quartic pair, and ten signed pointwise tests. All weak spectral
inequalities away from the nodes are absent from the alternative. -/
theorem synthesisIffNoCircuit :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ¬ Nonempty StaticEnd.Circuit := by
  constructor
  · intro h
    apply mt StaticEnd.criterion.mpr
    apply not_not.mpr
    intro K hs
    obtain ⟨b,hb,_,hr⟩ := h K hs
    exact ⟨b,hb,hr⟩
  intro h K hs
  have hp : SPR.General.P 9 := by
    by_contra hf
    exact h (StaticEnd.from_failure hf)
  obtain ⟨b,hb,h₀,h₉,hr⟩ :=
    Box.exists_numerator_of_strictRows hs (Box.strictRows_of_hasSPR hs (hp K hs))
  exact ⟨b,hb,(mul_pos h₀ h₉).ne',hr⟩

/-- A second exact criterion. One quartic, a nonsingular leading section
of order four, a scalar equality and ten strict signs suffice. The grid
uses four physical quartics with interlaced bands in a common orientation. -/
theorem synthesisIffNoHankelTest :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ¬ ∃ (L : StaticEnd.Grid) (G : ℝ[X]), L.test G := by
  rw [synthesisIffNoCircuit, ← StaticEnd.criterion, ← StaticEnd.Grid.exact_test]

/-- The four determinants fixing the lower coefficients are computed
directly from the true endpoint readings. No weak pair is supplied. -/
theorem synthesisIffNoDetectedGrid :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ¬ ∃ L : StaticEnd.Grid, L.detected := by
  rw [synthesisIffNoCircuit, ← StaticEnd.criterion, ← StaticEnd.Grid.determinant_criterion]

/-- Every grid passing the ten strict sign tests must have a strictly
positive oriented last moment. No invertibility premise is necessary. -/
theorem synthesisIffPositiveLast :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ∀ L : StaticEnd.Grid, L.positive := by
  rw [synthesisIffNoCircuit, ← StaticEnd.criterion, not_not,
    StaticEnd.Grid.positive_criterion]

/-- A division-free polynomial test for monic nonic synthesis.
Whenever the ten cofactors in the last column have the same strict
sign, the determinant must have that sign. -/
theorem synthesisIffCofactorSigns :
    (∀ K : Box 9, K.Stable →
      ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
        ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
    ∀ L : StaticEnd.Grid, L.oriented := by
  rw [synthesisIffPositiveLast, ← StaticEnd.Grid.positive_criterion,
    StaticEnd.Grid.oriented_criterion]

/-- A single real numerator, with both end coefficients nonzero, works on all
members of the given stable monic nonic box at every finite real frequency.
The nine closed intervals are independent and may be singletons. -/
theorem robustSPRExact (K : Box 9) (hs : K.Stable) :
    ∃ b : ℝ[X], b.natDegree = 9 ∧ b.coeff 0 * b.coeff 9 ≠ 0 ∧
      ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w :=
  synthesisIffFree.mpr FreeEndgame.no_actual K hs

/-- Unrestricted ninth-order synthesis in the common formulation. -/
theorem robustSPR : SPR.General.P 9 := by
  intro K hs
  obtain ⟨b,hd,_,hb⟩ := robustSPRExact K hs
  exact ⟨b,hd,hb⟩

end SPR.N9
