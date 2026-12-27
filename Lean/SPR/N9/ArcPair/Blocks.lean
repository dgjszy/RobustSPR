import SPR.N9.ArcPair.Support

/-!
# Two simple poles and two sorts of numerator
-/
namespace SPR.N9.ArcPair
noncomputable section
open Filter Topology Set

variable {a b c r s p q : ℝ}

/-- Positive barycentric interpolation between the two poles. -/
theorem split {f : ℝ → ℝ} (hr : r < b) (hb : b < s) (hs : s < p) (hp : p < q)
    (h₁ : Supported p q (fun t => f t / (t - r)))
    (h₂ : Supported p q (fun t => f t / (t - s))) :
    Supported p q (fun t => f t * (t - b) / ((t - r) * (t - s))) := by
  have e (t : ℝ) (ht : s < t) :
      (b - r) / (s - r) * (f t / (t - r)) + (s - b) / (s - r) * (f t / (t - s)) =
      f t * (t - b) / ((t - r) * (t - s)) := by
    have hs₀ := sub_pos.mpr (hr.trans hb)
    have ht₀ := sub_pos.mpr ht
    have ht₁ := sub_pos.mpr ((hr.trans hb).trans ht)
    field_simp
    ring
  have hsr := sub_pos.mpr (hr.trans hb)
  refine (h₁.combine h₂ (div_pos (sub_pos.mpr hr) hsr) (div_pos (sub_pos.mpr hb) hsr)).move
    (e p hs) ?_
  filter_upwards [Ioi_mem_nhds (hs.trans hp)] with t ht using e t ht

theorem simple (hr : r < a) (ha : a < p) (hp : p < q) :
    Supported p q (fun t => (t - a) / (t - r)) := by
  have e (t : ℝ) (ht : a < t) :
      0 * t + 1 - (a - r) / (t - r) = (t - a) / (t - r) := by
    have ht₀ := sub_pos.mpr (hr.trans ht)
    field_simp
    ring
  have f (t : ℝ) (ht : a < t) : 0 < 0 * t + 1 - (a - r) / (t - r) := by
    rw [e t ht]
    exact div_pos (sub_pos.mpr ht) (sub_pos.mpr (hr.trans ht))
  refine (one_pole (hr.trans ha) hp (sub_pos.mpr hr) le_rfl
    (f _ ha) (f _ (ha.trans hp))).move (e _ ha) ?_
  filter_upwards [Ioi_mem_nhds (ha.trans hp)] with t ht using e t ht

theorem double (ha : a < r) (hr : r < c) (hc : c < p) (hp : p < q) :
    Supported p q (fun t => (t - a) * (t - c) / (t - r)) := by
  have e (t : ℝ) (ht : c < t) :
      1 * t + (r - a - c) - (r - a) * (c - r) / (t - r) = (t - a) * (t - c) / (t - r) := by
    have ht₀ := sub_pos.mpr (hr.trans ht)
    field_simp
    ring
  have f (t : ℝ) (ht : c < t) : 0 < 1 * t + (r - a - c) - (r - a) * (c - r) / (t - r) := by
    rw [e t ht]
    exact div_pos (mul_pos (sub_pos.mpr (ha.trans (hr.trans ht))) (sub_pos.mpr ht))
      (sub_pos.mpr (hr.trans ht))
  refine (one_pole (hr.trans hc) hp (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hr))
    zero_le_one (f _ hc) (f _ (hc.trans hp))).move (e _ hc) ?_
  filter_upwards [Ioi_mem_nhds (hc.trans hp)] with t ht using e t ht

end
end SPR.N9.ArcPair
