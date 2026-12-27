import SPR.N8.Near12.Lines

/-!
# Exclusion of the first distance band, including q equal to e
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open BandTables12

theorem near_small (r : Bool) (h : R.p ≤ 3 / 2) :
    near false r R.b₀ R.y₀ (R.V - 1) (2 * R.p - 2) R.u < 0 := by
  have ht : 1 + (R.V - 1) = R.V := by ring
  have hp : 2 + (2 * R.p - 2) = 2 * R.p := by ring
  cases r
  · simp only [near, Bool.false_eq_true, if_false, H.N_eq, ht, hp]
    exact H.line_left h
  · simp only [near, Bool.false_eq_true, if_false, if_true, H.N_eq, ht, hp]
    exact H.line_right h

theorem near_high (r : Bool) (h : 3 / 2 ≤ R.p) :
    near true r R.b₀ R.y₀ (R.V - 1) 1 R.u < 0 := by
  have ht : 1 + (R.V - 1) = R.V := by ring
  have hp : (2:ℝ) + 1 = 2 * (3 / 2) := by norm_num
  simp only [near, if_true, H.N_eq, ht, hp]
  exact H.line_high h

/-- Only the two actual locations of the same u are compared. -/
theorem exclude_near (hv : R.V ≤ 2) (hq : R.q ≤ R.e) : False := by
  obtain ⟨r, hr, hr'⟩ : ∃ r : Bool, (r.toNat:ℝ) ≤ 2 * R.u ∧ 2 * R.u ≤ (r.toNat:ℝ) + 1 := by
    rcases le_total (2 * R.u) 1 with h|h
    · exact ⟨false, by norm_num;linarith only [H.up], by norm_num;linarith only [h]⟩
    · exact ⟨true, by norm_num;linarith only [h], by norm_num;linarith only [H.u1]⟩
  have ht := sub_nonneg.mpr H.V1.le
  have ht' : R.V - 1 ≤ 1 := by linarith only [hv]
  have hh := fun (hi : Bool) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) =>
    near_nonneg hi r H.b₀p.le (H.b₀1 hq) H.Y₀p.le ht ht' hx hx' hr hr'
  rcases le_total R.p (3 / 2) with h|h
  · exact (H.near_small r h).not_ge (hh false (by linarith only [H.p1]) (by linarith only [h]))
  · exact (H.near_high r h).not_ge (hh true zero_le_one le_rfl)

end Valid

end
end SPR.N8.Head12
