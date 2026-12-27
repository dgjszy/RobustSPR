import SPR.N9.Triangle.Real

/-!
# The affine lower bound for each low-root triangle

The same conclusion holds if either triangle contains the given point.
The parameter B is a genuine fraction of two gaps, strictly below one.
-/

noncomputable section
namespace SPR.N9.Triangle

variable {w : Bool} {R P B c : ℝ}

def region (w : Bool) (R P : ℝ) : Prop :=
  if w then P + 2 * R ≤ 1 else 1 ≤ P + 2 * R

theorem endpoint (b k : Bool) (hr : 0 < R) (hp : R < P) (hw : P + R < 1)
    (hg : region w R P) (hb : 0 ≤ B) (hu : B < 1) : 1 ≤ corner w b k R P B := by
  have hd := sub_pos.mpr hp
  have h₁ := sub_pos.mpr hu
  let X := if w then 1 - P - 2 * R else P + 2 * R - 1
  let Z := if w then R else 1 - P - R
  have hx : 0 ≤ X := by
    cases w <;> simp only [X,region,if_true,Bool.false_eq_true,if_false] at * <;> linarith
  have hz : 0 ≤ Z := by
    unfold Z
    split <;> linarith
  have he := raw (R := R / (P - R)) (P := P / (P - R)) (W := 1 / (P - R)) w b k
    (div_pos hr hd) (by field_simp; ring)
    (by rw [← add_div]; exact div_lt_div_of_pos_right hw hd)
    (div_nonneg hb h₁.le) (div_nonneg hx hd.le) (div_nonneg hz hd.le)
    (by cases w <;> simp only [X,Z,if_true,Bool.false_eq_true,if_false]; field_simp; ring)
    (by cases w <;> simp only [X,Z,if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring)
  have ht : B / (1 - B) / (1 + B / (1 - B)) = B := by
    rw [div_eq_iff (add_pos_of_pos_of_nonneg one_pos (div_nonneg hb h₁.le)).ne']
    field_simp
    ring
  rwa [div_div_div_cancel_right₀ hd.ne',div_div_div_cancel_right₀ hd.ne',div_one,div_one,ht] at he

theorem affine {A Q y m l u : ℝ} (hl : l ≤ c) (hu : c ≤ u)
    (ha : 1 ≤ bill A B Q y m l R P) (hb : 1 ≤ bill A B Q y m u R P) :
    1 ≤ bill A B Q y m c R P := by
  rcases hl.eq_or_lt with h | h
  · rwa [← h]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (h.trans_le hu))
  unfold bill at *
  simp only [div_eq_mul_inv] at *
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl)]

/-- The scalar price is at least one over the whole allowed interval. -/
theorem bound (hr : 0 < R) (hp : R < P) (hw : P + R < 1) (hg : region w R P)
    (hb : 0 ≤ B) (hu : B < 1) (hl : R + (P - R) * B ≤ c) (hc : c ≤ P) :
    1 ≤ bill (rate w R P B) B (cover w R P B) (loss w R P) (min 1 (rate w R P B)) c R P := by
  have h (k : Bool) : 1 ≤ bill (rate w R P B) B (cover w R P B) (loss w R P)
      (if k then 1 else rate w R P B) c R P :=
    affine hl hc (endpoint false k hr hp hw hg hb hu) (endpoint true k hr hp hw hg hb hu)
  rcases le_total 1 (rate w R P B) with hh | hh
  · rw [min_eq_left hh]
    exact h true
  · rw [min_eq_right hh]
    exact h false

end SPR.N9.Triangle
end
