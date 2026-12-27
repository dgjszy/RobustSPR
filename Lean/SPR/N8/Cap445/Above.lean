import SPR.N8.Cap445.Flat

/-!
# Coupling the two length bounds for products above four
-/

namespace SPR.N8.Cap445

noncomputable section

open Chart

variable {s t z d l : ℝ} {a c e : ℕ}

def highLen (a s t : ℝ) := 100 * s / (80 * s + 8 * a * (s + 1) + a * t * s)

theorem mixture (hs : 0 < s) (ht : 4 < t) (ha : 6 ≤ (a : ℝ))
    (hl : l ≤ maxLen a s) (hh : l * a * t ≤ 20) :
    l ≤ highLen a s t ∧ highLen a s t < 1 := by
  have hp : 0 < (a : ℝ) := by linarith only [ha]
  have hq : 0 < t := by linarith only [ht]
  have hr : 0 < 80 * s + 8 * a * (s + 1) + a * t * s := by positivity
  unfold maxLen at hl
  rw [le_div_iff₀ (by positivity)] at hl
  rw [highLen, le_div_iff₀ hr, div_lt_one hr]
  constructor
  · linear_combination 8 * hl + s * hh
  · linarith only [mul_le_mul_of_nonneg_right ha hs.le, hp,
      mul_pos (mul_pos hp hq) hs, hs]

theorem above_rep {v : ℝ} (hs : 0 < s) (hv : 0 ≤ v) (ha : 0 < (a : ℝ))
    (ht : t = 4 + (5 * s + 8) * v) :
    Represents (above.data (a : ℝ) (s - (2 + 4 * v)) v) s t v (highLen a s t) := by
  have hp : 0 < t := by rw [ht]; positivity
  simp only [data, add_sub_cancel, ← ht]
  exact ⟨zero_lt_one, by positivity, by ring, by ring, by ring,
    (div_mul_cancel₀ _ (show 80 * s + 8 * a * (s + 1) + a * t * s ≠ 0 by positivity)).symm⟩

/-- The start is reduced first, then the length is enlarged at this same product. -/
theorem above_bound (h : Box z s t d l) (ha : (a, c, e) ∈ refined)
    (hp : 6 ≤ (a : ℝ)) (he : 0 < (e : ℝ)) (hs : 0 < s)
    (ht : 4 < t) (hl : l ≤ maxLen a s) (hb : l * a * t ≤ 20)
    (hk : t ≤ 4 + 2 * d * (s + 4) + 3 * d ^ 2) :
    original z s t d l ≤ (c : ℝ) / e := by
  let v := (t - 4) / (5 * s + 8)
  have h₁ : 2 ≤ s := by nlinarith only [h.ts, ht, hs]
  have hv : 0 < v := div_pos (sub_pos.mpr ht) (by positivity)
  have h₀ : 0 < (a : ℝ) := by linarith only [hp]
  have h₂ : (5 * s + 8) * v = t - 4 := mul_div_cancel₀ _ (by positivity)
  have hd : v ≤ d := by
    unfold v
    rw [div_le_iff₀ (by positivity)]
    linarith only [hk, mul_nonneg h.dp (sub_nonneg.mpr h.ds)]
  have hu : 2 + 4 * v ≤ s := by
    apply le_of_mul_le_mul_left _ (show 0 < 5 * s + 8 by positivity)
    linarith only [h₂, h.ts, mul_nonneg hs.le (sub_nonneg.mpr h₁)]
  have hh : Box z s t v l := {h with dp := hv.le, ds := hd.trans h.ds}
  obtain ⟨hm, hm'⟩ := mixture hs ht hp hl hb
  apply le_trans (h.start_mono hv.le hd)
  apply le_trans (hh.original_mono le_rfl hm hm')
  apply original_le _ he h.zp h.sp h.tp hv.le hh.ds (h.lp.trans_le hm) hm'
  exact use_chart (fine ha (by decide : above ∈ originalRows)) (sub_nonneg.mpr hu) hv.le
    h.zp h.z1 (above_rep hs hv.le h₀ (by linarith only [h₂]))

end
end SPR.N8.Cap445
