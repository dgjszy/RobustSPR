import SPR.General.QuarticLift.Scale
import SPR.General.QuarticLift.Candidate

/-!
# Open tests at each of the two scales
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Tests at frequencies which remain finite as ε goes to zero. -/
def low (v : RowSpace (m + 1)) (x : RowSpace (m + 4)) (R P e w : ℝ) : ℝ :=
  Segment.pairing (source (m + 1) (polynomial v) R P (e ^ 2)) (candidate x (e ^ 2)) w

theorem low_zero (v : RowSpace (m + 1)) (x : RowSpace (m + 4)) (R P w : ℝ) :
    low v x R P 0 w = Segment.pairing (polynomial v) (polynomial (rest (rest x))) w := by
  simp [low, candidate_eq, source]

theorem low_continuous (v : RowSpace (m + 1)) (P w : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × RowSpace (m + 4) ↦ low v p.2 p.1.1 P p.1.2 w) := by
  have hc : Continuous (fun p : (ℝ × ℝ) × RowSpace (m + 4) ↦
      Segment.value (polynomial (rest (rest p.2))) (axis w)) :=
    (Pole.evaluation_continuous _).comp
      (continuous_rest.comp (continuous_rest.comp continuous_snd))
  simp only [low, Segment.pairing, candidate_eq, source, Segment.value,
    eval₂_add, eval₂_mul, eval₂_C, Complex.coe_algebraMap] at *
  fun_prop

variable (J : RawBox (m + 1)) (P : ℝ)

/-- A negative value of either limiting test is detectable on the original
frequency axis at all sufficiently small positive parameters. -/
def bad (p : (ℝ × ℝ) × RowSpace (m + 4)) : Prop :=
  ∃ v ∈ Icc J.lower J.upper, (∃ w, low v p.2 p.1.1 P p.1.2 w < 0) ∨
    ∃ u : ℝ, 0 < u ∧ high v p.2 p.1.1 P p.1.2 u < 0

theorem bad_open : IsOpen {p | bad J P p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨v, hv, (⟨w, hw⟩|⟨u, hu, h⟩)⟩
  · apply Filter.mem_of_superset ((isOpen_lt (low_continuous v P w)
      continuous_const).mem_nhds hw)
    exact fun _ h ↦ ⟨v, hv, .inl ⟨w, h⟩⟩
  apply Filter.mem_of_superset ((isOpen_lt (high_continuous v P u)
    continuous_const).mem_nhds h)
  exact fun _ hh ↦ ⟨v, hv, .inr ⟨u, hu, hh⟩⟩

end
end SPR.General.QuarticLift
