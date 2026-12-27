import SPR.N8.Triple.Cost

/-!
# Scalar coefficient check on region 5
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

set_option maxHeartbeats 900000 in
-- Expand the polynomial only after clearing positive denominators.
theorem far {a z : ℝ} (ha : 7 / 10 ≤ a) (hz : 0 < z) (hd : z ≤ 1 / 2) :
    0 < cert a (1 * (1 + a) - 1) ((a + 2 * (1 - z)) / z) (4 + 2 * a) z (1) (0) := by
  obtain ⟨y,hy,rfl⟩ := invert hz hd
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ha
  unfold cert cut
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

end
end SPR.N8.Triple
