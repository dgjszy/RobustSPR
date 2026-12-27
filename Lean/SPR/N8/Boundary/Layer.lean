import SPR.N8.Translation.FirstLoss
import SPR.N8.Translation.Failure
import SPR.N8.Survivors

/-!
# Witnesses on translated layers

Each layer carries its own unit reference, physical moments, and phase
decomposition. Witnesses are indexed by the actual box. The shift and
retained fraction are data, so convergence can be imposed on them without
any continuity hypothesis on the chosen contacts.
-/

namespace SPR.N8

open Polynomial SPR.General

noncomputable section

-- Keep the polynomial opaque while Lean checks the dependent fields.
attribute [local irreducible] WideBoxes.polynomial in
/-- Full witness of a failed stable box, with its own two cuts and actual contacts. -/
structure Witness (K : Box 8) where
  stable : K.Stable
  failed : ¬ K.HasSPR
  cert : K.ContactCertificate
  rows : FiniteContactWitness K (numeratorPoly cert.weak)
  phase : ReferencePhase (numeratorPoly cert.weak)
  chart : PhaseChart
  left : ℕ
  right : ℕ
  actual : PhaseChart.Realizes rows phase chart left right

namespace Witness

variable {K : Box 8} (w : Witness K)

/-- Cut pair in the physical chart. -/
def cuts : ℕ × ℕ := (w.left,w.right)

theorem survives : w.cuts ∈ w.chart.survivors :=
  w.actual.survives w.stable w.failed w.cert

theorem of_certificate (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate) :
    Nonempty (Witness K) := by
  obtain ⟨T⟩ := exists_finiteContactWitness hs hf D
  obtain ⟨B⟩ := exists_referencePhase hs hf D
  obtain ⟨k, p, q, h, _⟩ := PhaseChart.exists_realization hs hf D T B
  exact ⟨⟨hs,hf,D,T,B,k,p,q,h⟩⟩

theorem of_failure (hf : ¬ RobustSPRStatement) : ∃ K, Nonempty (Witness K) := by
  obtain ⟨K,hs,h,⟨D⟩⟩ := firstLoss hf
  exact ⟨K, of_certificate hs h D⟩

theorem positive_chart (h : w.chart = .positive) :
    PhaseChart.Realizes w.rows w.phase .positive w.left w.right :=
  h ▸ w.actual

end Witness

namespace Shift

/-- A positive fraction of the translated even width with an actual witness. -/
structure Layer (K : Box 8) where
  c : ℝ
  hc : 0 ≤ c
  r : ℝ
  hr : 0 < r
  cap : r ≤ 1
  source : Box 8
  witness : Witness source
  even_end : ∀ u, evenEnd source u = even K c r u
  odd_end : ∀ u, oddEnd source u = odd K c u

variable {K : Box 8}

namespace Layer

variable (s : Layer K)

/-- The unit weak numerator. -/
abbrev weak := numeratorPoly s.witness.cert.weak

/-- The last lower-even root. -/
def lastRoot := bandPoint s.witness.stable 6 false

/-- First selected positive squared frequency for a positive-first chart. -/
def node := s.witness.rows.node 0

/-- Make a new choice of witness for every shift. -/
theorem exists_at (w : Witness K) (h : w.chart = .positive) {c : ℝ}
    (hc : 0 < c) (hl : c < firstEven w.stable) :
    ∃ s : Layer K, s.c = c := by
  have hh := (w.positive_chart h).shift_fails w.stable w.failed w.cert hc hl
  obtain ⟨r,hr,hu,hf,⟨D⟩⟩ := first_loss K hc.le w.stable w.failed hl hh
  have hs := stable hc.le hr.le w.stable w.failed hl hu
  obtain ⟨u⟩ := Witness.of_certificate hs hf D
  exact ⟨⟨c,hc.le,r,hr,hu,_,u,evenEnd_box K c r hc.le hr.le,
    oddEnd_box K c r hc.le hr.le⟩,rfl⟩

end Layer
end Shift
end
end SPR.N8
