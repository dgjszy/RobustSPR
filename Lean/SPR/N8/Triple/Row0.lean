import SPR.N8.Triple.Cost

/-!
# Scalar coefficient check on region 1
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

set_option maxHeartbeats 900000 in
-- Expand the polynomial only after clearing positive denominators.
theorem mild0 {a z : ℝ} (ha : 0 ≤ a) (hb : a < 1 / 16) (hz : z ≤ 1) (hd : 1 - z < a ^ 2) :
    0 < cert a (7 / 5 * (1 + a) - 1) (7 / 4 * (1 + a) - 1) (4 + 2 * a) z (7 / 5) (1 / 2) := by
  obtain ⟨x,hx,h⟩ := compact ha hb
  obtain ⟨y,hy,hy₀⟩ := small hz hd
  rw [hy₀,h]
  unfold cert cut
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 900000 in
-- Expand the polynomial only after clearing positive denominators.
theorem sharp0 {a z : ℝ} (ha : 0 ≤ a) (hb : a < 1 / 16) (hz : z ≤ 1) (hd : 1 - z < a ^ 2) :
    0 < cert a (2 * (1 + a) - 1) (5 / 2 * (1 + a) - 1) (2) z (2) (1 / 2) := by
  obtain ⟨x,hx,h⟩ := compact ha hb
  obtain ⟨y,hy,hy₀⟩ := small hz hd
  rw [hy₀,h]
  unfold cert cut
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

end
end SPR.N8.Triple
