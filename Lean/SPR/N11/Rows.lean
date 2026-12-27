import SPR.N11.Data

/-!
# Pole rows of the four-interval box

The extra coefficient at power minus one becomes the constant of g.
After removing the positive squared frequency the test on g against s*a
is O_g E_a - E_g O_a. All four choices are members of the independent box.
-/

namespace SPR.N11

open Polynomial General General.RadiusBound

noncomputable section

/-- Select the upper or lower real axis and the upper or lower odd axis. -/
def corner (u v : Bool) : Fin 12 → ℝ :=
  ![1, 17408000, if u then lo 2 else hi 2, 2743918592000000, 23253350792000000,
    if v then hi 5 else lo 5, if u then lo 6 else hi 6, 23253350792000000,
    2743918592000000, if v then hi 9 else lo 9, 17408000, 1]

private theorem bounds_corner (u v : Bool) (i : Fin 12) :
    lo i ≤ corner u v i ∧ corner u v i ≤ hi i := by
  cases u <;> cases v <;> fin_cases i <;> simp [corner, hi, lo] <;> norm_num

private theorem member (u v : Bool) :
    ∃ a, box.Contains a ∧ vec a = corner u v := by
  let a := monicPoly (n := 11) (fun i ↦ corner u v i.castSucc)
  have ha : box.Contains a :=
    box.contains_monicPoly _ (fun i ↦ bounds_corner u v i.castSucc)
  refine ⟨a, ha, ?_⟩
  funext i
  induction i using Fin.lastCases with
  | last =>
    change a.coeff 11 = 1
    rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
  | cast i => exact coeff_monicPoly (fun j : Fin 11 ↦ corner u v j.castSucc) i

/-- Real block through degree twelve. -/
def ge (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  x 0 - x 2*t + x 4*t^2 - x 6*t^3 + x 8*t^4 - x 10*t^5 + x 12*t^6

/-- Imaginary block through degree thirteen, including the extra high coordinate. -/
def go (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  x 1 - x 3*t + x 5*t^2 - x 7*t^3 + x 9*t^4 - x 11*t^5 + x 13*t^6

private theorem even_thirteen {g : ℝ[X]} (hd : g.natDegree ≤ 13) (t : ℝ) :
    (evenAxis g).eval t = ge g.coeff t := by
  have hb : (evenAxis g).natDegree < 7 := Nat.lt_succ_of_le (evenAxis_degree_le hd)
  rw [eval_eq_sum_range' hb]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, ge]
  ring

private theorem odd_thirteen {g : ℝ[X]} (hd : g.natDegree ≤ 13) (t : ℝ) :
    (oddAxis g).eval t = go g.coeff t := by
  have hb : (oddAxis g).natDegree < 7 := Nat.lt_succ_of_le (oddAxis_degree_le hd)
  rw [eval_eq_sum_range' hb]
  norm_num [Finset.sum_range_succ, coeff_oddAxis, go]
  ring

/-- Signed test at a prescribed squared frequency. -/
def row (x : ℕ → ℝ) (u v : Bool) (t : ℝ) : ℝ :=
  go x t * axis (corner u v) t false - ge x t * axis (corner u v) t true

private theorem score {a g : ℝ[X]} (ha : box.Contains a) (hd : g.natDegree ≤ 13)
    {u v : Bool} (hv : vec a = corner u v) (w : ℝ) :
    Segment.pairing (X * a) g w = w^2 * row g.coeff u v (w^2) := by
  have hdeg : (X * a).natDegree ≤ 13 := by
    rw [natDegree_X_mul ha.1.ne_zero, ha.2.1]
    decide
  have hzero := coeff_eq_zero_of_natDegree_lt
    (show a.natDegree < 12 by rw [ha.2.1]; decide)
  rw [pairing_axes, even_thirteen hd, odd_thirteen hd, even_thirteen hdeg, odd_thirteen hdeg,
    row, ← hv]
  simp [ge, go, axis, vec, coeff_X_mul, hzero]
  ring

/-- All finite positive-frequency tests on the pole problem imply each row inequality. -/
theorem row_nonneg {g : ℝ[X]} (hd : g.natDegree ≤ 13)
    (h : ∀ a, box.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing (X * a) g w)
    (u v : Bool) (t : ℝ) (ht : 0 < t) : 0 ≤ row g.coeff u v t := by
  obtain ⟨a, ha, hv⟩ := member u v
  have hn := h _ ha (Real.sqrt t)
  rw [score ha hd hv, Real.sq_sqrt ht.le] at hn
  exact nonneg_of_mul_nonneg_right hn ht

end
end SPR.N11
