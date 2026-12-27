import SPR.N9.Words.Padding

/-!
# From actual ten-row dependence to a chart and its three cuts

All members, nodes, heights and weights remain those of the same
canonical obstruction. The chart indexes them and supplies no new
polynomial data.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss

variable {K : Box 9} {b : ℝ[X]} {A : Alternating K b} {k : Chart}

theorem Chart.Matches.ordered (h : k.Matches A) (hb : Reference K b)
    (B : ReferencePhase b) : k.Ordered (fun i ↦ padded B (A.row i)) := by
  constructor
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    exact padded_mono B _ hb (A.ordered hlt)
  · intro i j hij hi
    have hj : k.up j = false := by rw [hij,Chart.up_step,hi]; rfl
    exact padded_step B _ hb (A.ordered (show i < j by omega))
      ((h.up_iff i).mp hi) ((h.down_iff j).mp hj)
  · by_cases hk : k = .positive
    · subst k
      exact Nat.zero_le _
    have hm : k.up 0 = false := by simp [Chart.up,hk]
    rw [Chart.base,if_neg hk]
    exact padded_lower B _ hb ((h.down_iff 0).mp hm)
  · have hu := padded_upper B (A.row 9) hb
    by_cases hk : k = .positive
    · subst k
      exact hu.1
    have hp : k.up 9 = true := by simp [Chart.up,hk]
    rw [Chart.base,Chart.allowance,if_neg hk,if_neg hk]
    exact hu.2 ((h.up_iff 9).mp hp)
  · exact fun hz ↦ padded_zero B _ (h.left.mp hz)
  · exact fun hz ↦ padded_one B _ (h.right.mp hz)

/-- The cuts refer to compact slots, even for a chart with missing ends. -/
structure Pattern where
  chart : Chart
  p : ℕ
  q : ℕ
  r : ℕ
  deriving DecidableEq, Repr

namespace Pattern

variable (d : Pattern)

def legal : Prop := d.chart.Legal d.p d.q d.r

instance : Decidable d.legal := by unfold legal; infer_instance

def cell (i : ℕ) : ℕ := d.chart.cell d.p d.q d.r i

def source (i : ℕ) : ℕ :=
  if d.chart.up i then d.cell i + 1 else d.cell i - 1

/-- The physical word omits all endpoint padding. -/
def word : List ℕ := ((List.range 10).filter d.chart.live).map d.cell

end Pattern

/-- A realization contains the full physical data on the original box. -/
structure Realization (K : Box 9) (b : ℝ[X]) (d : Pattern) where
  ref : Reference K b
  support : Alternating K b
  canonical : support.Canonical
  phase : ReferencePhase b
  mode : d.chart.Matches support
  legal : d.legal
  slots : ∀ i : Fin 10, padded phase (support.row i) = d.cell i

theorem realize (h : Reference K b) (A : Alternating K b) (hc : A.Canonical) :
    ∃ d : Pattern, Nonempty (Realization K b d) := by
  obtain ⟨B⟩ := h.phase
  obtain ⟨k,hm⟩ := Chart.exists_match A
  obtain ⟨p,q,r,hl,he⟩ := (hm.ordered h B).cuts
  exact ⟨⟨k,p,q,r⟩,⟨⟨h,A,hc,B,hm,hl,he⟩⟩⟩

/-- Exact global criterion. Full width is imposed on the extracted witness
only, while the proposition on the left allows every singleton interval. -/
theorem pattern_iff :
    ¬ P 9 ↔ ∃ K : Box 9, (∀ j, K.lower j < K.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), Nonempty (Realization K b d) := by
  rw [not_P_iff_canonical (by decide : 3 ≤ 9) (by decide)]
  constructor
  · rintro ⟨J,hw,f,hf,T,ht⟩
    exact ⟨J,hw,f,realize hf T ht⟩
  · rintro ⟨J,hw,f,d,⟨R⟩⟩
    exact ⟨J,hw,f,R.ref,R.support,R.canonical⟩

/-- Same-box criterion if a specific weak numerator is already given. -/
theorem same_box_iff (hs : K.Stable) (hb : b ≠ 0) (hd : b.natDegree ≤ 9)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) :
    ¬ K.HasSPR ↔ ∃ d : Pattern, Nonempty (Realization K b d) := by
  rw [failure_iff_given_weak (by decide) hs hb hd hw]
  constructor
  · rintro ⟨h,⟨T⟩⟩
    obtain ⟨S,hS⟩ := T.canonical (by decide) h
    exact realize h S hS
  · rintro ⟨d,⟨R⟩⟩
    exact ⟨R.ref,⟨R.support⟩⟩

end SPR.N9

