import SPR.N9.Quartet.Bounds

/-!
# A single alternative suffices to compare all the monomials
-/

namespace SPR.N9.Quartet

noncomputable section


/-- A right slope ceiling or a sufficiently large left node. -/
def Allowed (m p l k : ℝ) : Prop :=
  (2 - k) / p + (1 / (l - p)) / 2 < 1 + 1 / p ∨ 2 < m

namespace Allowed

variable {m p l k h : ℝ}

theorem root (hp : 0 < p) (he : p = m + 1) (hl : p < l)
    (hr : (2 - k) / p + (1 / (l - p)) / 2 < 1 + 1 / p) : p < 2 * (m + k) * (l - p) := by
  have hd := sub_pos.mpr hl
  field_simp at hr
  linarith only [hr,congrArg (fun z => 2 * (l - p) * z) he]

theorem positive (ha : Allowed m p l k) (hp : 0 < p) (he : p = m + 1) (hl : p < l)
    (hk : -2 ≤ k) : 0 < m + k := by
  rcases ha with hr|hr
  · have hh := hp.trans (root hp he hl hr)
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hh (sub_pos.mpr hl).le) zero_le_two
  linarith only [hr,hk]

theorem all (ha : Allowed m p l k) (hm : 0 < m) (he : p = m + 1) (hl : p < l)
    (hk : -2 ≤ k) (hh : 0 < h) (hd : h < m) (hs : 2 * l * (m - h) < h * m)
    (hf : 4 * (m - h) < h) (i : ℕ) (hi : i ≤ 4) : pays i m h k := by
  have hp : 0 < p := by linarith only [he,hm]
  have hb := ha.positive hp he hl hk
  rcases ha with hr|hr
  · apply by_small hm hh hd hb _ i hi
    have ht : (m + 1) * (1 + 2 * (m + k)) < 2 * l * (m + k) := by
      rw [←he]
      linarith only [root hp he hl hr]
    linarith only [mul_lt_mul_of_pos_left ht (sub_pos.mpr hd),mul_lt_mul_of_pos_right hs hb]
  exact by_large hr.le hf hd hk i hi

end Allowed

end
end SPR.N9.Quartet

