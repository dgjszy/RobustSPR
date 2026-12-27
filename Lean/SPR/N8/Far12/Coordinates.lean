import SPR.N8.Far12.Frame

/-!
# Choosing an admissible chart from the physical distances
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem choose_side {N : ℝ} (hn : 0 < N) :
    ∃ (r : Bool) (w : ℝ), 0 ≤ w ∧ w ≤ 1 ∧
      (if r then 3 * N - (N + N * R.q) * w else (2 * N - N * R.q) * w) = 3 * N * R.u ∧
      (r = false → 3 * R.u ≤ 2 - R.q) := by
  rcases le_total (3 * R.u) (2 - R.q) with h|h
  · have hp : 0 < 2 - R.q := by linarith only [H.q1]
    refine ⟨false, 3 * R.u / (2 - R.q), div_nonneg (by have := H.up;positivity) hp.le,
      (div_le_one hp).mpr h, ?_, fun _ => h⟩
    simp only [Bool.false_eq_true, if_false]
    field_simp
  · have hp := add_pos one_pos H.qp
    refine ⟨true, 3 * (1 - R.u) / (1 + R.q), div_nonneg (by have := H.u1';positivity) hp.le,
      (div_le_one hp).mpr (by linarith only [h]), ?_, by simp⟩
    simp only [if_true]
    field_simp
    ring

theorem make_chart (l : Bool) {y E z N : ℝ}
    (hy : 0 ≤ y) (he : 0 ≤ E) (hz : 0 ≤ z) (hz' : l = false → z ≤ 1)
    (hn : 0 < N) (h₀ : (if l then 1 + y + E else 1 + y + 2 * E) = N)
    (h₁ : (if l then y else 1 + E) = N * R.q) (h₂ : E = N * R.e)
    (h₃ : (if l then 2 + z else 1 + z) = R.V) :
    ∃ C : Chart, C.Fits R := by
  obtain ⟨r, w, hw, hw', hb, hs⟩ := H.choose_side hn
  refine ⟨⟨l, r, y, E, z, w⟩, hy, he, hz, hz', hw, hw',
    by simpa only [Chart.N, h₀] using hn, ?_, ?_, h₃, ?_, hs⟩
  · simp only [Chart.Q, Chart.N, h₀, h₁]
  · simpa only [Chart.N, h₀] using h₂
  · simp only [Chart.b, Chart.U, Chart.N, Chart.Q, h₀, h₁, hb]

theorem chart_long (hv : 2 ≤ R.V) : ∃ C : Chart, C.Fits R := by
  let N := 1 / (1 - R.q - R.e)
  have h : 0 < 1 - R.q - R.e := by linarith only [H.qe]
  have hn := one_div_pos.mpr h
  have he : N * (1 - R.q - R.e) = 1 := one_div_mul_cancel h.ne'
  exact H.make_chart true (mul_pos hn H.qp).le (mul_pos hn H.ep).le
    (sub_nonneg.mpr hv) (by simp) hn
    (by simp only [if_true]; change 1 + N * R.q + N * R.e = N;linarith only [he])
    rfl rfl (by simp)

theorem chart_middle (hv : R.V ≤ 2) (hq : R.e < R.q) : ∃ C : Chart, C.Fits R := by
  let N := 1 / (R.q - R.e)
  have h := sub_pos.mpr hq
  have hn := one_div_pos.mpr h
  have he : N * (R.q - R.e) = 1 := one_div_mul_cancel h.ne'
  exact H.make_chart false (mul_pos hn (show 0 < 1 - R.q - R.e by linarith only [H.qe])).le
    (mul_pos hn H.ep).le (sub_nonneg.mpr H.V1.le) (by intro;linarith only [hv]) hn
    (by change 1 + N * (1 - R.q - R.e) + 2 * (N * R.e) = N;linarith only [he])
    (by change 1 + N * R.e = N * R.q;linarith only [he]) rfl (by simp)

end Valid

end
end SPR.N8.Head12
