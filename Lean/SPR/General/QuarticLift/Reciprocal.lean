import SPR.General.QuarticLift.Tests
import SPR.General.QuarticLift.Values

/-!
# The highest two terms of a weak higher direction
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- The original pairing divided by the dominant squared power, written
as a continuous expression in reciprocal frequency. -/
def reverseTest (y : RowSpace (m + 2)) (v : RowSpace (m + 1)) (w : ℂ) : ℝ :=
  beam w (back (rest (rest y)) w) (back (rest v) w) (top (rest y)) (top y) (top v)

theorem reverse_zero (y : RowSpace (m + 2)) (v : RowSpace (m + 1)) :
    reverseTest y v 0 = top (rest y) * top v - top y * top (rest v) := by
  simp [reverseTest, beam]

theorem reverse_continuous (y : RowSpace (m + 2)) :
    Continuous (fun p : ℂ × RowSpace (m + 1) ↦ reverseTest y p.2 p.1) := by
  have hc : Continuous (fun p : ℂ × RowSpace (m + 1) ↦ back (rest p.2) p.1) :=
    continuous_back.comp ((continuous_rest.comp continuous_snd).prodMk continuous_fst)
  have hd : Continuous (fun p : ℂ × RowSpace (m + 1) ↦ back (rest (rest y)) p.1) :=
    continuous_back.comp (f := fun p : ℂ × RowSpace (m + 1) ↦ (rest (rest y), p.1))
      (continuous_const.prodMk continuous_fst)
  unfold reverseTest beam
  fun_prop

theorem reverse_eq (y : RowSpace (m + 2)) (v : RowSpace (m + 1)) {w : ℝ} (h : w ≠ 0) :
    Segment.pairing (polynomial v) (polynomial y) w =
      reverseTest y v (axis w)⁻¹ * Complex.normSq ((axis w) ^ (m + 1)) := by
  let x : RowSpace (m + 4) := Fin.snoc (Fin.snoc y 0) 0
  have hx : rest (rest x) = y := by funext i; simp [x, rest]
  have hn := axis_ne_zero h
  have hy : (((0 : ℝ) ^ 2 : ℝ) : ℂ) * (axis w) ^ 2 = -(0 : ℝ) := by simp
  have h₁ := tested_source v hn 0 0 hy
  have h₂ := tested_candidate x hn hy
  simp only [source, candidate_eq, hx, zero_pow (by decide : 2 ≠ 0), zero_mul, map_zero,
    add_zero, sub_zero, Complex.ofReal_zero] at h₁ h₂
  have hf (a b z : ℂ) : ((b * z) * star (a * z)).re = (b * star a).re * Complex.normSq z := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  unfold Segment.pairing reverseTest
  rw [← show axis w = Complex.I * (w : ℂ) from rfl, h₁, h₂, hf, beam_eq hn (by simp [axis])]

theorem tail_nonneg (y : RowSpace (m + 2)) (v : RowSpace (m + 1))
    (hw : ∀ w, 0 ≤ Segment.pairing (polynomial v) (polynomial y) w) :
    top y * top (rest v) ≤ top (rest y) * top v := by
  have ht' : Continuous (fun t : ℝ ↦ (axis (-t), v)) := by unfold axis; fun_prop
  have hc := (reverse_continuous y).comp ht'
  change Continuous (fun t : ℝ ↦ reverseTest y v (axis (-t))) at hc
  have ht : 0 ≤ reverseTest y v (axis (-(0 : ℝ))) := by
    refine ge_of_tendsto (hc.tendsto 0 |>.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (hp : 0 < t)
    have hn := (inv_pos.mpr hp).ne'
    have h := hw t⁻¹
    rw [reverse_eq y v hn, RawBox.inv_axis, inv_inv] at h
    exact nonneg_of_mul_nonneg_left h
      (Complex.normSq_pos.mpr (pow_ne_zero _ (axis_ne_zero hn)))
  rw [neg_zero, show axis 0 = 0 by simp [axis], reverse_zero] at ht
  exact sub_nonneg.mp ht

end
end SPR.General.QuarticLift
