import SPR.General.Loss.Spectrum

/-!
# The four physical parity corners at arbitrary order

Signs of the two reference axes choose a corner. Each coefficient
endpoint is determined by the matching axis and the parity of the
corresponding power of squared frequency.
-/

namespace SPR.General.Loss

open Polynomial Set RadiusBound

noncomputable section

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

/-- True chooses the upper endpoint of the *axis* value. -/
def corner (K : Box n) (e o : Bool) : ℝ[X] :=
  monicPoly fun j : Fin n ↦
    let v := if j.val % 2 = 0 then e else o
    if v == (j.val / 2 % 2 == 0) then K.upper j else K.lower j

theorem corner_coeff (K : Box n) (e o : Bool) (j : Fin n) :
    (corner K e o).coeff j =
      if (if j.val % 2 = 0 then e else o) == (j.val / 2 % 2 == 0)
        then K.upper j else K.lower j := coeff_monicPoly _ j

theorem corner_mem (K : Box n) (e o : Bool) : K.Contains (corner K e o) := by
  apply K.contains_monicPoly
  intro j
  dsimp only
  split_ifs <;> first | exact ⟨K.ordered j, le_rfl⟩ | exact ⟨le_rfl, K.ordered j⟩

private theorem pick {x y : ℝ} (hx : 0 < x) (hy : y ≠ 0) (k : ℕ) (l u : ℝ) :
    (if 0 < (-x)^k * y then l else u) =
      if decide (y < 0) == (k % 2 == 0) then u else l := by
  have hp := pow_pos hx k
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [(Nat.even_iff.mpr hk).neg_pow]
    rcases lt_or_gt_of_ne hy with hh | hh
    · rw [if_neg (mul_neg_of_pos_of_neg hp hh).not_gt]
      simp [hh,hk]
    · rw [if_pos (mul_pos hp hh)]
      simp [hh.not_gt,hk]
  · rw [(Nat.odd_iff.mpr hk).neg_pow]
    rcases lt_or_gt_of_ne hy with hh | hh
    · rw [if_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hp) hh)]
      simp [hh,hk]
    · rw [if_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hh).not_gt]
      simp [hh.not_gt,hk]

theorem contact_corner (K : Box n) (b : ℝ[X]) {w : ℝ} (hw : 0 < w)
    (he : (evenAxis b).eval (w ^ 2) ≠ 0) (ho : (oddAxis b).eval (w ^ 2) ≠ 0) :
    contactVertex K b w = corner K (decide ((evenAxis b).eval (w ^ 2) < 0))
      (decide ((oddAxis b).eval (w ^ 2) < 0)) := by
  have hx := sq_pos_of_pos hw
  unfold contactVertex corner
  congr 1
  funext j
  dsimp only [contactSlope]
  by_cases hj : j.val % 2 = 0
  · simp only [if_pos hj]
    exact pick hx he _ _ _
  · simp only [if_neg hj]
    have hs : w ^ 2 * (oddAxis b).eval (w ^ 2) < 0 ↔ (oddAxis b).eval (w ^ 2) < 0 :=
      ⟨fun h ↦ neg_of_mul_neg_right h hx.le,mul_neg_of_pos_of_neg hx⟩
    simpa only [hs] using pick hx (mul_ne_zero hx.ne' ho) (j.val / 2) (K.lower j) (K.upper j)

/-- At an interior support point, recover the physical contact on the
positive-frequency branch, with both reference signs defined. -/
theorem Row.physical (R : Row K b) (h : Reference K b) (hi : R.coord ∈ Ioo (0 : ℝ) 1) :
    ∃ w : ℝ, 0 < w ∧ w ^ 2 / (1 + w ^ 2) = R.coord ∧
      Segment.pairing R.den b w = 0 ∧ (evenAxis b).eval (w ^ 2) ≠ 0 ∧
      (oddAxis b).eval (w ^ 2) ≠ 0 := by
  obtain ⟨w,hw,he⟩ := positive_frequency hi
  have hh := R.tight h
  rw [spectrum_eval h.degree,← he,rowDot_polynomial R.mem h.degree] at hh
  have hc := (div_eq_zero_iff.mp hh).resolve_right (by positivity)
  exact ⟨w,hw,he,hc,h.axes_ne R.mem hw.ne' hc⟩

end
end SPR.General.Loss

