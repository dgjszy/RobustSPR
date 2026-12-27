import SPR.N8.RootRead
import SPR.N8.EndRead
import SPR.N8.BandPaths

/-!
# Physical realization of a comparison path

One sufficiently large finite tail point works for every reading of a
given test. The other points and their strict comparisons are those of
the actual witness even when unused root events coincide with contacts.
-/

namespace SPR.N8

open Polynomial Filter SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (hs : K.Stable) {b : ℝ[X]}

/-- Interpret a sample as a real squared frequency. An out-of-range
contact has a dummy value and is rejected by the validity test. -/
def Sample.point (T : FiniteContactWitness K b) (k : PhaseChart) (R : ℝ) : Sample → ℝ
  | .zero => 0
  | .root j u => bandPoint hs j u
  | .touch i => if hi : i < k.rows then (T.frequency (k.rowIndex ⟨i,hi⟩))^2 else 0
  | .tail => R

/-- A common finite upper bound on the actual samples. -/
structure TailPoint (T : FiniteContactWitness K b) (R : ℝ) : Prop where
  pos : 0 < R
  roots : ∀ j, sourceRootEvents K hs j < R
  contacts : ∀ i, (T.frequency i)^2 < R

theorem eventually_tailPoint (T : FiniteContactWitness K b) :
    ∀ᶠ R in atTop, TailPoint hs T R := by
  have h₁ : ∀ᶠ R in atTop, ∀ j, sourceRootEvents K hs j < R :=
    eventually_all.mpr fun j ↦ eventually_gt_atTop _
  have h₂ : ∀ᶠ R in atTop, ∀ i, (T.frequency i)^2 < R :=
    eventually_all.mpr fun i ↦ eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop 0, h₁, h₂] with R hR h h' using ⟨hR, h, h'⟩

variable (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  {T : FiniteContactWitness K (numeratorPoly D.weak)} {B : ReferencePhase (numeratorPoly D.weak)}
  {k : PhaseChart} {p q : ℕ}

include hs hf

/-- The strict order checker never infers a comparison between two points
which could coincide under the hypotheses. -/
theorem PhaseChart.Realizes.point_lt (h : PhaseChart.Realizes T B k p q)
    {R : ℝ} (hR : TailPoint hs T R) (a c : Sample)
    (ha : a.valid k = true) (hc : c.valid k = true) (hlt : Sample.before k p q a c = true) :
    a.point hs T k R < c.point hs T k R := by
  cases a <;> cases c <;> try contradiction
  · exact bandPoint_pos hs _ _
  · rename_i i
    simp only [Sample.valid, decide_eq_true_eq] at hc
    rw [Sample.point, Sample.point, dif_pos hc]
    exact sq_pos_of_pos (T.physical _ (h.mem ⟨i,hc⟩)).1
  · exact hR.pos
  · exact sourceRootEvents_strictMono hs hf (of_decide_eq_true hlt)
  · rename_i j u i
    simp only [Sample.valid, decide_eq_true_eq] at hc
    rw [Sample.point, Sample.point, dif_pos hc]
    exact h.band_lt_touch hs hf D ⟨i,hc⟩ j u hlt
  · rename_i j u
    exact hR.roots (rootIndex j u)
  · rename_i i j u
    simp only [Sample.valid, decide_eq_true_eq] at ha
    rw [Sample.point, Sample.point, dif_pos ha]
    exact h.touch_lt_band hs hf D ⟨i,ha⟩ j u hlt
  · rename_i i l
    simp only [Sample.valid, decide_eq_true_eq] at ha hc
    simp only [Sample.before, decide_eq_true_eq] at hlt
    rw [Sample.point, Sample.point, dif_pos ha, dif_pos hc]
    exact T.ordered _ (h.mem ⟨i,ha⟩) _ (h.mem ⟨l,hc⟩) (k.rowIndex_strictMono hlt)
  · simp only [Sample.valid, decide_eq_true_eq] at ha
    rw [Sample.point, dif_pos ha]
    exact hR.contacts _

/-- Every readable bit is a strict sign at its interpretation. The single
tail choice is uniform over the whole path. -/
theorem PhaseChart.Realizes.signed_points (h : PhaseChart.Realizes T B k p q)
    (t : Test) :
    ∀ᶠ R in atTop, ∀ a : Sample, t.readable k p q a = true →
      Signed (t.bit k p q a)
        ((t.poly K (numeratorPoly D.weak)).eval (a.point hs T k R)) := by
  have ht : ∀ᶠ R in atTop, ∀ v : Bool, t.read k p q .tail = some v →
      Signed v ((t.poly K (numeratorPoly D.weak)).eval R) := by
    refine eventually_all.mpr fun v ↦ ?_
    by_cases hv : t.read k p q .tail = some v
    · exact (t.tail_read hs D h.toMatches hv).mono (fun _ H _ ↦ H)
    · exact Eventually.of_forall fun _ H ↦ (hv H).elim
  filter_upwards [ht] with R htail
  intro a ha
  obtain ⟨hval, hread⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hread
  rw [Test.bit, hv]
  cases a with
  | zero => exact t.zero_read hs hf D h.toMatches hv
  | tail => exact htail v hv
  | root j u => exact t.root_read hs hf D j u hv
  | touch i =>
    simp only [Sample.valid, decide_eq_true_eq] at hval
    rw [Sample.point, dif_pos hval]
    exact h.contact_read hs hf D ⟨i,hval⟩ t hv

end
end SPR.N8
