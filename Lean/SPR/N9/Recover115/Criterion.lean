import SPR.N9.Recover115.Optimum

/-!
# Exact elimination for the reduced scalar inequality
-/
namespace SPR.N9.Recover115
noncomputable section

open SPR.N8

/-- The extremal test is attained in the open interval, so both directions
retain the strict inequality. -/
theorem criterion {t e k d m : ℝ} (ht : 0 < t) (he : 0 < e) (hk : 0 < k)
    (hd : 0 < d) :
    (∃ w, 0 < w ∧ w < t ∧ m + (e/(t-w) + k/w + d*w) < 1) ↔
      ∀ z, 0 < z → z < t → 0 < k-d*z^2 → m + test t e k d z < 1 := by
  constructor
  · rintro ⟨w,hw,hwt,hw1⟩ z _ _ hz
    have hh := share (sub_pos.mpr hwt) hw he.le hz.le hd
    rw [sub_add_cancel] at hh
    exact (add_le_add_right hh m).trans_lt hw1
  intro h
  obtain ⟨z,hz,hzt,hq⟩ := root ht he hk hd
  obtain ⟨hp,hh⟩ := equal hz hzt he hq
  exact ⟨z,hz,hzt,hh ▸ h z hz hzt hp⟩

end
end SPR.N9.Recover115
