import SPR.General.QuarticLift.Tests
import SPR.General.QuarticLift.Values

/-!
# Every negative rescaled test is an actual finite frequency test
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

private theorem factor (a b z : ℂ) :
    ((b * z) * star (a * z)).re = (b * star a).re * Complex.normSq z := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

theorem pairing_eq (v : RowSpace (m + 1)) (x : RowSpace (m + 4)) (R P : ℝ)
    {e u : ℝ} (he : 0 < e) (hu : 0 < u) :
    low v x R P e (Real.sqrt u / e) =
      high v x R P e u * Complex.normSq ((axis (Real.sqrt u / e)) ^ (m + 1)) := by
  obtain ⟨hn, hi, hy⟩ := rescale he hu
  have hz : (axis (Real.sqrt u / e)).re = 0 := by simp [axis]
  unfold low Segment.pairing high
  dsimp only
  rw [← show axis (Real.sqrt u / e) = Complex.I * ((Real.sqrt u / e : ℝ) : ℂ) from rfl]
  rw [tested_source v hn R P hy, tested_candidate x hn hy, factor, ← hi, beam_eq hn hz]

variable {J : RawBox (m + 1)} {R P e : ℝ}

theorem blocks (hr : 0 < R) (hp : 0 < P) (he : 0 < e)
    (hh : ∀ x ∈ stdSimplex ℝ (Fin (m + 5)), bad J P ((R, e), x)) :
    (family J hr hp (sq_pos_of_pos he)).Blocks (m + 4) := by
  intro b hb hd hn
  obtain ⟨x, hx, c, hc, hb⟩ := normalize (sq_pos_of_pos he) hb hd hn
  obtain ⟨v, hv, ht⟩ := hh x hx
  have hf : ∃ w, low v x R P e w < 0 := by
    rcases ht with h|⟨u, hu, h⟩
    · exact h
    refine ⟨Real.sqrt u / e, ?_⟩
    rw [pairing_eq v x R P he hu]
    exact mul_neg_of_neg_of_pos h
      (Complex.normSq_pos.mpr (pow_ne_zero _ (rescale he hu).1))
  obtain ⟨w, hw⟩ := hf
  refine ⟨_, (contains hr hp (sq_pos_of_pos he)).mpr ⟨v, hv, rfl⟩, w, ?_⟩
  have hmul (q : ℝ[X]) : Segment.pairing q (C c * b) w = c * Segment.pairing q b w := by
    simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
    ring
  rw [low, hb, hmul] at hw
  exact neg_of_mul_neg_right hw hc.le

end
end SPR.General.QuarticLift
