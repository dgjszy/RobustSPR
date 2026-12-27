import SPR.N9.Quartet.Bounds

/-!
# At unit spacing one value inequality works for every size of the first contact
-/

namespace SPR.N9.Quartet

noncomputable section


def reading (i : ℕ) (t h : ℝ) := t ^ i * (t - h) / t ^ 3

theorem value_bound {m h : ℝ} (hm : 0 < m) (hh : 4 * (m - h) < h) (hd : h < m)
    (i : ℕ) (hi : i ≤ 4) :
    m / (m + 1) * reading i (m + 1) h ≤ entry i m h 1 (1 - m) := by
  let s := h / (m - h) - 4
  have hp := sub_pos.mpr hd
  have hs : 0 ≤ s := sub_nonneg.mpr ((lt_div_iff₀ hp).mpr hh).le
  have he : h = largeRoot m s := by
    unfold largeRoot s
    rw [add_sub_cancel]
    rw [show 5 + (h / (m - h) - 4) = m / (m - h) by field_simp; ring]
    field_simp
  rw [he]
  interval_cases i <;> norm_num [entry,reading,largeRoot] <;> field_simp <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

end
end SPR.N9.Quartet

