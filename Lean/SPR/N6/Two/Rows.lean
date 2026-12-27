import SPR.N6.Two.Box

/-!
# Six rational rows with a seventh numerator coefficient
-/

namespace SPR.N6.Two

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Divide the physical pairing by t, using a zero numerator constant. -/
def row (g : ℕ → ℝ) (u v : Bool) (t : ℝ) : ℝ :=
  let a := corner u v
  (g 1 - g 3 * t + g 5 * t^2 - g 7 * t^3) * (a 1 - a 3 * t + a 5 * t^2) -
    (g 2 - g 4 * t + g 6 * t^2) * (a 0 - a 2 * t + a 4 * t^2 - a 6 * t^3)

private theorem axes {p : ℝ[X]} (hd : p.natDegree ≤ 7) (t : ℝ) :
    (evenAxis p).eval t = p.coeff 0 - p.coeff 2 * t + p.coeff 4 * t^2 - p.coeff 6 * t^3 ∧
    (oddAxis p).eval t = p.coeff 1 - p.coeff 3 * t + p.coeff 5 * t^2 - p.coeff 7 * t^3 := by
  have he : (evenAxis p).natDegree < 4 := Nat.lt_succ_of_le (evenAxis_degree_le hd)
  have ho : (oddAxis p).natDegree < 4 := Nat.lt_succ_of_le (oddAxis_degree_le hd)
  rw [eval_eq_sum_range' he, eval_eq_sum_range' ho]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, coeff_oddAxis]
  constructor <;> ring

theorem read (hd : b.natDegree ≤ 7) (hz : b.coeff 0 = 0)
    (hw : ∀ a, box.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w)
    (u v : Bool) (t : ℝ) (ht : 0 < t) : 0 ≤ row b.coeff u v t := by
  have ha := member u v
  have hp := hw _ ha (Real.sqrt t)
  have ea := axes (ha.1.trans_le (by decide : 6 ≤ 7)) t
  have eb := axes hd t
  have hc (i : Fin 7) := polynomial_coeff (n := 6) (corner u v) i
  have hn := coeff_eq_zero_of_natDegree_lt (ha.1.trans_lt (by decide : 6 < 7))
  rw [pairing_axes,Real.sq_sqrt ht.le,ea.1,ea.2,eb.1,eb.2,hz,hn] at hp
  apply nonneg_of_mul_nonneg_right _ ht
  unfold row
  dsimp only
  rw [← hc 0, ← hc 1, ← hc 2, ← hc 3, ← hc 4, ← hc 5, ← hc 6]
  convert hp using 1
  ring!

end
end SPR.N6.Two
