import SPR.N8.Cap445.Clear
import SPR.N8.Cap445.Start

/-!
# The two unshifted charts below product four
-/

namespace SPR.N8.Cap445

noncomputable section

open Chart

variable {s t z d l : ℝ} {a c e : ℕ}

def maxLen (a s : ℝ) := 10 * s / (10 * s + a * (1 + s))

theorem small_rep (hs : 0 < s) (hh : s ≤ 2) (ha : 0 < (a : ℝ)) :
    ∃ u : ℝ, 0 ≤ u ∧ Represents (small.data (a : ℝ) u 0) s (s ^ 2) 0 (maxLen a s) := by
  let u := 2 / s - 1
  have hu : 0 ≤ u := sub_nonneg.mpr ((one_le_div hs).mpr hh)
  have he : s * (1 + u) = 2 := by unfold u; field_simp; ring
  have ht : s * (3 + u) = 2 * (1 + s) := by linarith only [he]
  refine ⟨u, hu, ?_⟩
  simp only [data]
  refine ⟨by positivity, by positivity, ?_, ?_, by ring, ?_⟩
  · rw [sq, ← mul_assoc, he]
  · rw [← mul_pow, he]
    norm_num
  · change 20 = maxLen a s * (20 + a * (3 + u))
    rw [maxLen, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination -10 * a * ht

theorem flat_rep (hs : 2 ≤ s) (ha : 0 < (a : ℝ)) :
    Represents (flat.data (a : ℝ) (s - 2) 0) s 4 0 (maxLen a s) := by
  have hp : 0 < s := by linarith
  rw [data, show 2 + (s - 2) = s by ring, show 3 + (s - 2) = 1 + s by ring]
  exact ⟨zero_lt_one, by positivity, by ring, by ring, by ring,
    (div_mul_cancel₀ _ (show 10 * s + a * (1 + s) ≠ 0 by positivity)).symm⟩

theorem under (h : Box z s t d l) (ha : (a, c, e) ∈ refined)
    (hp : 0 < (a : ℝ)) (he : 0 < (e : ℝ)) (hs : 0 < s)
    (ht : t ≤ 4) (hl : l ≤ maxLen a s) : original z s t d l ≤ (c : ℝ) / e := by
  have hh : Box z s t 0 l := {h with dp := le_rfl, ds := hs.le}
  have hm : maxLen a s < 1 := (div_lt_one (by positivity)).mpr
    (lt_add_of_pos_right _ (by positivity))
  apply le_trans (h.start_mono le_rfl h.dp)
  rcases le_total s 2 with h₂ | h₂
  · obtain ⟨u, hu, hu'⟩ := small_rep hs h₂ hp
    exact (hh.original_mono h.ts hl hm).trans (original_le
      (use_chart (fine ha (by decide : small ∈ originalRows)) hu le_rfl h.zp h.z1 hu')
        he h.zp hs.le (sq_nonneg _) le_rfl hs.le (h.lp.trans_le hl) hm)
  · exact (hh.original_mono ht hl hm).trans (original_le
      (use_chart (fine ha (by decide : flat ∈ originalRows)) (sub_nonneg.mpr h₂)
        le_rfl h.zp h.z1 (flat_rep h₂ hp))
        he h.zp hs.le (by norm_num) le_rfl hs.le (h.lp.trans_le hl) hm)

end
end SPR.N8.Cap445
