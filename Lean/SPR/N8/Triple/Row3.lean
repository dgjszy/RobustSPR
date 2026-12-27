import SPR.N8.Triple.Cost

/-!
# Scalar coefficient check on region 4
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

set_option maxHeartbeats 900000 in
-- Expand the polynomial only after clearing positive denominators.
theorem mild3 {a z : ℝ} (ha : 1 / 2 ≤ a) (hz : 0 < z) (hd : z ≤ 2 / 3) :
    0 < cert a (7 / 5 * (1 + a) - 1) ((a + 2 * (1 - z)) / z) (4 + 2 * a) z (7 / 5) (0) := by
  obtain ⟨y,hy,rfl⟩ := invert hz hd
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ha
  unfold cert cut
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 900000 in
-- Expand the polynomial only after clearing positive denominators.
theorem sharp3 {a z : ℝ} (ha : 1 / 2 ≤ a) (hz : 0 < z) (hd : z ≤ 2 / 3) :
    0 < cert a (2 * (1 + a) - 1) ((a + 2 * (1 - z)) / z) (2) z (2) (0) := by
  obtain ⟨y,hy,rfl⟩ := invert hz hd
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ha
  unfold cert cut
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

end
end SPR.N8.Triple
