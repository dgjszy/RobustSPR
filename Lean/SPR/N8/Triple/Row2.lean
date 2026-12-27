import SPR.N8.Triple.Cost

/-!
# Scalar coefficient check on region 3
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

set_option maxHeartbeats 900000 in
-- Expand the polynomial only after clearing positive denominators.
theorem mild2 {a z : ℝ} (ha : 1 / 2 ≤ a) (hz : z ≤ 1) (hd : 1 - z < 1 / 3) :
    0 < cert a (7 / 5 * (1 + a) - 1) (7 / 4 * (1 + a) - 1) (4 + 2 * a) z (7 / 5) (0) := by
  obtain ⟨y,hy,hy₀⟩ := compact (sub_nonneg.mpr hz) hd
  rw [zero_add] at hy₀
  rw [show z = 1-1/3*y/(1+y) by linarith only [hy₀]]
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ha
  unfold cert cut
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 900000 in
-- Expand the polynomial only after clearing positive denominators.
theorem sharp2 {a z : ℝ} (ha : 1 / 2 ≤ a) (hz : z ≤ 1) (hd : 1 - z < 1 / 3) :
    0 < cert a (2 * (1 + a) - 1) (5 / 2 * (1 + a) - 1) (2) z (2) (0) := by
  obtain ⟨y,hy,hy₀⟩ := compact (sub_nonneg.mpr hz) hd
  rw [zero_add] at hy₀
  rw [show z = 1-1/3*y/(1+y) by linarith only [hy₀]]
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ha
  unfold cert cut
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

end
end SPR.N8.Triple
