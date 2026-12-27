import SPR.N11.Rows
import SPR.General.Pole.Both

/-!
# Twelve rows exclude an extra term at each end

Five positive nodes and their reciprocals control the two blocks. A final
reciprocal pair controls the extra terms. Exact rational linear arithmetic
gives a contradiction with the positive sum of a nonzero nonnegative vector.
-/

namespace SPR.N11

open Polynomial General

private theorem mass {g : ℝ[X]} (hd : g.natDegree ≤ 13) (hne : g ≠ 0)
    (hp : ∀ j, 0 ≤ g.coeff j) : 0 < ∑ i ∈ Finset.range 14, g.coeff i := by
  apply Finset.sum_pos' (fun i _ ↦ hp i)
  exact ⟨g.natDegree, Finset.mem_range.mpr (by omega),
    lt_of_le_of_ne (hp _) (leadingCoeff_ne_zero.mpr hne).symm⟩

set_option maxHeartbeats 4500000 in
-- The twelve exact rows involve powers of rational numbers through degree eleven.
private theorem obstruction (x : ℕ → ℝ) (hp : ∀ j, 0 ≤ x j)
    (hm : 0 < ∑ i ∈ Finset.range 14, x i)
    (h : ∀ (u v : Bool) (t : ℝ), 0 < t → 0 ≤ row x u v t) : False := by
  have p := h false false (1/1000000000000000) (by norm_num)
  have q := h true true 1000000000000000 (by norm_num)
  have a := h true false (10001/1564650000000) (by norm_num)
  have b := h true true (9999/1483520000000) (by norm_num)
  have c := h false true (50001/463600000000) (by norm_num)
  have d := h false false (499/579500000) (by norm_num)
  have e := h false false (40/1159000) (by norm_num)
  have ar := h true false (1564650000000/10001) (by norm_num)
  have br := h false false (1483520000000/9999) (by norm_num)
  have cr := h false true (463600000000/50001) (by norm_num)
  have dr := h true true (579500000/499) (by norm_num)
  have er := h true true (1159000/40) (by norm_num)
  simp [row, ge, go, axis, corner, lo, hi] at p q a b c d e ar br cr dr er
  norm_num [Finset.sum_range_succ] at hm p q a b c d e ar br cr dr er
  linarith only [hm, p, q, a, b, c, d, e, ar, br, cr, dr, er, hp 1, hp 12]

/-- This stable four-interval seed excludes the nonnegative pole cone. -/
theorem both : box.BlocksEnds := by
  intro g hne hd hp
  by_contra! h
  exact obstruction g.coeff hp (mass hd hne hp) (row_nonneg hd h)

/-- In particular, the seed can be used for successive shifts at the low end. -/
theorem blocks : box.BlocksPole := both.pole

end SPR.N11
