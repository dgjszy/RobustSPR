import SPR.N8.Far12.Coordinates
import SPR.N8.Far12.Price

/-!
# All three price bands are impossible
-/

namespace SPR.N8.Head12

noncomputable section

namespace Chart.Fits

variable {R : Frame} {C : Chart} (p : C.Fits R) (H : Valid R)
include p H

theorem impossible : False := by
  have h := C.checked p
  have he := H.far_conflict (p.gG H) p.v0 p.v1
  have ht := mul_pos (mul_pos (mul_pos p.Up (p.sp H))
    (mul_pos (mul_pos p.Up (p.dp H)) (p.fp H))) (p.tp H)
  rw [p.j_eq H, p.a_eq H, p.a₁_eq H] at h
  linarith only [h, mul_lt_mul_of_pos_left he ht]

end Chart.Fits

/-- This contradiction covers both endpoints of each subdivision. -/
theorem Valid.impossible {R : Frame} (H : Valid R) : False := by
  rcases le_total R.V 2 with h|h
  · rcases le_or_gt R.q R.e with hq|hq
    · exact H.exclude_near h hq
    · obtain ⟨C, p⟩ := H.chart_middle h hq
      exact p.impossible H
  · obtain ⟨C, p⟩ := H.chart_long h
    exact p.impossible H

end
end SPR.N8.Head12
