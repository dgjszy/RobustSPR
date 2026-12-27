import SPR.N5.Block.Three

/-!
# Six rows excluding the whole space of quartics

The equations of the trivial kernel and the positive dependence are
checked together by linear inequalities. There is no sign restriction
on any candidate coefficient.
-/

namespace SPR.N5.Block

open Polynomial General General.WideBoxes General.RadiusBound

noncomputable section

/-- The original pairing at squared frequency t, with the selected physical corner. -/
def row (b : ℝ[X]) (u v : Bool) (t : ℝ) : ℝ :=
  let a := corner u v
  (b.coeff 0 - b.coeff 2 * t + b.coeff 4 * t^2) * (a 0 - a 2 * t + a 4 * t^2) +
    t * (b.coeff 1 - b.coeff 3 * t) * (a 1 - a 3 * t + a 5 * t^2)

private theorem axes {p : ℝ[X]} (hd : p.natDegree ≤ 5) (t : ℝ) :
    (evenAxis p).eval t = p.coeff 0 - p.coeff 2 * t + p.coeff 4 * t^2 ∧
    (oddAxis p).eval t = p.coeff 1 - p.coeff 3 * t + p.coeff 5 * t^2 := by
  have he : (evenAxis p).natDegree < 3 := Nat.lt_succ_of_le (evenAxis_degree_le hd)
  have ho : (oddAxis p).natDegree < 3 := Nat.lt_succ_of_le (oddAxis_degree_le hd)
  rw [eval_eq_sum_range' he, eval_eq_sum_range' ho]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, coeff_oddAxis]
  constructor <;> ring

private theorem read {b : ℝ[X]} (hd : b.natDegree ≤ 4)
    (hw : ∀ a, box.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w)
    (u v : Bool) (t : ℝ) (ht : 0 < t) : 0 ≤ row b u v t := by
  have ha := corner_mem u v
  have h := hw _ ha (Real.sqrt t)
  have ea := axes ha.1.le t
  have eb := axes (hd.trans (by decide : 4 ≤ 5)) t
  have c (i : Fin 6) := polynomial_coeff (n := 5) (corner u v) i
  rw [pairing_axes, Real.sq_sqrt ht.le, ea.1, ea.2, eb.1, eb.2,
    coeff_eq_zero_of_natDegree_lt (show b.natDegree < 5 from Nat.lt_succ_of_le hd),
    zero_mul, add_zero] at h
  unfold row
  dsimp only
  rw [← c 0, ← c 1, ← c 2, ← c 3, ← c 4, ← c 5]
  exact h

set_option maxHeartbeats 1300000 in
-- Each of five coefficients requires two rational linear implications from the six rows.
/-- The nonnegative half-spaces at the six physical tests intersect only at zero. -/
theorem trivial {b : ℝ[X]} (hd : b.natDegree ≤ 4)
    (hw : ∀ a, box.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w) : b = 0 := by
  have p := read hd hw false false (1 / 200) (by norm_num)
  have q := read hd hw true false (99 / 100) (by norm_num)
  have r := read hd hw true true (101 / 5) (by norm_num)
  have s := read hd hw false true 120 (by norm_num)
  have u := read hd hw false true 200000 (by norm_num)
  have v := read hd hw true false 1 (by norm_num)
  simp [row, corner] at p q r s u v
  norm_num at p q r s u v
  ext j
  rw [coeff_zero]
  by_cases hj : j ≤ 4
  · interval_cases j <;> linarith only [p, q, r, s, u, v]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end
end SPR.N5.Block
