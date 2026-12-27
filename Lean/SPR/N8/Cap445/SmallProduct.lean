import SPR.N8.Cap445.Clear
import SPR.N8.Cap445.Length

/-!
# The first two charts for a product at most one
-/

namespace SPR.N8.Cap445

noncomputable section

open Chart

variable {z s t l : ℝ} (h : Box z s t 0 l)
  {a c e : ℕ} (ha : (a, c, e) ∈ simple) (he : 0 < (e : ℝ))
include h ha he

theorem near_bound (hs : s < 1) : shifted z s t l ≤ (c : ℝ) / e := by
  let v := s / (1 - s)
  have hp := sub_pos.mpr hs
  have hv : 0 ≤ v := div_nonneg h.sp hp.le
  have hv' : 0 < 1 + v := add_pos_of_pos_of_nonneg zero_lt_one hv
  have hh : s * (1 + v) = v := by unfold v; field_simp; ring
  have hd : Represents (near.data (a : ℝ) 0 v) s (s ^ 2) 0 1 := by
    simp only [data]
    refine ⟨by positivity, zero_lt_one, ?_, ?_, by ring, by ring⟩
    · rw [sq, ← mul_assoc, hh]
    · rw [← mul_pow, hh]
  exact (h.simple_mono rfl h.ts h.l1 le_rfl).trans (shifted_le
    (use_chart (basic ha (by decide : near ∈ shiftedRows)) le_rfl hv h.zp h.z1 hd)
      he h.zp h.z1 h.sp (sq_nonneg s) zero_le_one le_rfl)

theorem long_bound (hs : 1 ≤ s) (ht : t ≤ 1) : shifted z s t l ≤ (c : ℝ) / e := by
  have hd : Represents (long.data (a : ℝ) (s - 1) 0) s 1 0 1 := by
    simp only [data]
    exact ⟨zero_lt_one, zero_lt_one, by ring, by ring, by ring, by ring⟩
  exact (h.simple_mono rfl ht h.l1 le_rfl).trans (shifted_le
    (use_chart (basic ha (by decide : long ∈ shiftedRows)) (sub_nonneg.mpr hs) le_rfl
      h.zp h.z1 hd) he h.zp h.z1 h.sp zero_le_one zero_le_one le_rfl)

end
end SPR.N8.Cap445
