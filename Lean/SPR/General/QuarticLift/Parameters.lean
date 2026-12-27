import SPR.General.QuarticLift.Gap

/-!
# Choosing the nearly marginal quartic from two original intervals
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable (J : RawBox (m + 1))

/-- Original lower and upper leading coefficients, and upper coefficient
immediately below them. -/
def lower : ℝ := top J.lower
def upper : ℝ := top J.upper
def prev : ℝ := top (rest J.upper)

/-- At the limiting parameter the even part of the worst quartic is
P (u - L)(u - U). -/
def scale : ℝ := prev J / (lower J * upper J)

def rate : ℝ := scale J * (lower J + upper J)

theorem lower_pos : 0 < lower J := J.positive _
theorem upper_pos : 0 < upper J := (J.positive _).trans_le (J.ordered _)
theorem prev_pos : 0 < prev J := (J.positive _).trans_le (J.ordered _)
theorem scale_pos : 0 < scale J := div_pos (prev_pos J) (mul_pos (lower_pos J) (upper_pos J))
theorem rate_pos : 0 < rate J := mul_pos (scale_pos J) (add_pos (lower_pos J) (upper_pos J))

theorem scale_eq : scale J * lower J * upper J = prev J := by
  rw [mul_assoc, scale, div_mul_cancel₀ _ (mul_pos (lower_pos J) (upper_pos J)).ne']

theorem gap {R : ℝ} (hr : rate J < R) : Gap J R (scale J) := by
  intro v hv
  have hl : lower J ≤ top v := hv.1 _
  have hu : top v ≤ upper J := hv.2 _
  have ha : top (rest v) ≤ prev J := hv.2 _
  apply ha.trans_lt
  have ht := (lower_pos J).trans_le hl
  have h := mul_nonneg (scale_pos J).le
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
  rw [← scale_eq J]
  unfold rate at hr
  linarith only [h, mul_lt_mul_of_pos_left hr ht]

theorem endpoint {B : ℝ} (hb : B = lower J ∨ B = upper J) :
    ∃ v ∈ Icc J.lower J.upper, top v = B ∧ top (rest v) = prev J := by
  let v : RowSpace (m + 1) := Fin.snoc (rest J.upper) B
  refine ⟨v, ?_, ?_⟩
  · constructor <;> intro i <;> induction i using Fin.lastCases with
    | last =>
      have h := J.ordered (Fin.last (m + 1))
      rcases hb with rfl|rfl <;> simp [v, lower, upper, top, h]
    | cast j =>
      simp [v, rest, J.ordered]
  simp [v, prev, top, rest]

end
end SPR.General.QuarticLift
