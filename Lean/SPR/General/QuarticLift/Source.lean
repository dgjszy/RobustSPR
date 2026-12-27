import SPR.General.QuarticLift.Rows

/-!
# Three frozen coefficients above the original leader
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {R P ε : ℝ}

/-- Append the fixed coefficients εR, ε, ε²P. -/
def source (n : ℕ) (a : ℝ[X]) (R P ε : ℝ) : ℝ[X] :=
  a + C (ε * R) * X ^ (n + 1) + C ε * X ^ (n + 2) + C (ε ^ 2 * P) * X ^ (n + 3)

def family (K : RawBox n) (hr : 0 < R) (hp : 0 < P) (he : 0 < ε) : RawBox (n + 3) :=
  ((K.extend _ (mul_pos he hr)).extend ε he).extend _ (mul_pos (sq_pos_of_pos he) hp)

theorem contains (hr : 0 < R) (hp : 0 < P) (he : 0 < ε) :
    (family K hr hp he).Contains b ↔ ∃ v ∈ Icc K.lower K.upper,
      b = source n (polynomial v) R P ε := by
  unfold family
  simp only [RawBox.contains_extend]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨v, hv, rfl⟩ := as_row ha
    exact ⟨v, hv, rfl⟩
  rintro ⟨v, hv, rfl⟩
  exact ⟨_, ⟨_, ⟨_, member hv, rfl⟩, rfl⟩, rfl⟩

/-- At large frequencies first divide by the power just below the
old leading term. The remaining variable y is ε z². -/
theorem value_source (v : RowSpace (m + 1)) {z : ℂ} (hz : z ≠ 0) (R P ε : ℝ) :
    Segment.value (source (m + 1) (polynomial v) R P ε) z =
      (back (rest v) z⁻¹ + R * ((ε : ℂ) * z ^ 2) + P * ((ε : ℂ) * z ^ 2) ^ 2 +
        z * (top v + (ε : ℂ) * z ^ 2)) * z ^ m := by
  unfold source
  rw [peel v]
  simp only [Segment.value, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [show eval₂ (algebraMap ℝ ℂ) z (polynomial (rest v)) = _ from value_back _ hz]
  simp only [pow_add, pow_one]
  ring

theorem source_continuous (R P : ℝ) :
    Continuous (fun x : ℝ × (RowSpace n × ℂ) ↦
      Segment.value (source n (polynomial x.2.1) R P x.1) x.2.2) := by
  have hc := (value_continuous (n := n)).comp (continuous_snd (X := ℝ))
  simp only [source, Segment.value, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow,
    eval₂_X, Complex.coe_algebraMap]
  simp only [Function.comp_def, Segment.value] at hc
  fun_prop (disch := assumption)

end
end SPR.General.QuarticLift
