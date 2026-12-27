import SPR.General.Split.Positions
import SPR.General.RadiusBound.Axes

/-!
# Exact physical axis intervals

The two axes are attained independently at every squared frequency.
Normalized displacement -1 selects the lower axis edge, and +1 its upper
edge. Their choice does not depend on the particular positive frequency.
-/

namespace SPR.General.Split

open Polynomial WideBoxes RadiusBound

noncomputable section

variable {n p m : ℕ} {K : RawBox n} {a : ℝ[X]}

/-- The signed polynomial on one of the two axes. -/
def axisPoly (p : ℕ) (a : ℝ[X]) : ℝ[X] := if p = 0 then evenAxis a else oddAxis a

theorem axis_coeff (hp : p ≤ 1) (a : ℝ[X]) (j : ℕ) :
    (axisPoly p a).coeff j = (-1)^j * a.coeff (2*j+p) := by
  interval_cases p
  · exact coeff_evenAxis a j
  · exact coeff_oddAxis a j

theorem axis_le (hp : p ≤ 1) (ha : a.natDegree ≤ n) :
    (axisPoly p a).natDegree ≤ (n - p) / 2 := by
  interval_cases p
  · exact evenAxis_degree_le ha
  · exact oddAxis_degree_le ha

theorem axis_eval (hn : 1 ≤ n) (hp : p ≤ 1) (ha : a.natDegree ≤ n) (t : ℝ) :
    (axisPoly p a).eval t =
      ∑ j : Fin (length n p), a.coeff (power n p j) * (-t)^j.val := by
  have hd : (axisPoly p a).natDegree < length n p := by
    have := axis_le hp ha
    unfold length
    omega
  rw [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [axis_coeff hp, neg_pow]
  simp only [power]
  ring

/-- Any box member obeys the two interval constraints simultaneously. -/
theorem in_interval (hn : 1 ≤ n) (hp : p ≤ 1) (ha : K.Contains a) {t : ℝ} (ht : 0 ≤ t) :
    |(axisPoly p a).eval t - (part n p K.lower K.upper).value t| ≤
      (part n p K.lower K.upper).radius t := by
  rw [axis_eval hn hp ha.1.le, Axis.value, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← sub_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg ht]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht _)
  obtain ⟨hl, hu⟩ := ha.2 (power n p j)
  simp only [part]
  rw [abs_le]
  constructor <;> linarith only [hl, hu]

/-- Select the axis by moving coefficients in alternating directions. -/
def select (X : Axis ℝ m) (z : ℝ) (j : Fin m) : ℝ :=
  X.lo j + X.w j + z * (-1)^j.val * X.w j

private theorem select_bound (K : RawBox n) {z : ℝ} (hz : |z| ≤ 1)
    (j : Fin (length n p)) :
    K.lower (power n p j) ≤ select (part n p K.lower K.upper) z j ∧
    select (part n p K.lower K.upper) z j ≤ K.upper (power n p j) := by
  have hz' : |z * (-1)^j.val| ≤ 1 := by simpa [abs_mul, abs_pow] using hz
  have hw : 0 ≤ (part n p K.lower K.upper).w j :=
    div_nonneg (sub_nonneg.mpr (K.ordered _)) (by norm_num)
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp hz').1 hw
  have hu := mul_le_mul_of_nonneg_right (abs_le.mp hz').2 hw
  simp only [select, part] at hl hu ⊢
  constructor <;> linarith only [hl, hu]

/-- An actual polynomial realizing any two normalized displacements. -/
def point (K : RawBox n) (e o : ℝ) : ℝ[X] :=
  polynomial (join n (select (part n 0 K.lower K.upper) e) (select (part n 1 K.lower K.upper) o))

theorem point_mem (K : RawBox n) {e o : ℝ} (he : |e| ≤ 1) (ho : |o| ≤ 1) :
    K.Contains (point K e o) := by
  apply K.contains_polynomial
  apply each_power
  · intro j
    rw [join_even]
    exact select_bound K he j
  · intro j
    rw [join_odd]
    exact select_bound K ho j

theorem point_eval (hn : 1 ≤ n) (hp : p ≤ 1) (K : RawBox n) (e o t : ℝ) :
    (axisPoly p (point K e o)).eval t =
      (part n p K.lower K.upper).value t +
      (if p = 0 then e else o) * (part n p K.lower K.upper).radius t := by
  have hd : (point K e o).natDegree ≤ n := polynomial_degree_le _
  have hc (j : Fin (length n p)) :
      (point K e o).coeff (power n p j) =
        select (part n p K.lower K.upper) (if p = 0 then e else o) j := by
    rw [point, polynomial_coeff]
    interval_cases p <;> simp
  rw [axis_eval hn hp hd, Axis.value, Axis.radius, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hc, select, add_mul, neg_pow]
  have h : (-1 : ℝ)^j.val * (-1)^j.val = 1 := by rw [← mul_pow]; norm_num
  linear_combination (if p = 0 then e else o) * (part n p K.lower K.upper).w j * t^j.val * h

private theorem displacement {f u y : ℝ} (hy : |y - f| ≤ u) :
    ∃ z : ℝ, |z| ≤ 1 ∧ f + z * u = y := by
  rcases (abs_nonneg _).trans hy |>.eq_or_lt with he | hu
  · have he' := abs_nonpos_iff.mp (hy.trans_eq he.symm)
    exact ⟨0, by norm_num, by linarith⟩
  · refine ⟨(y - f) / u, ?_, ?_⟩
    · rwa [abs_div, abs_of_pos hu, div_le_iff₀ hu, one_mul]
    · rw [div_mul_cancel₀ _ hu.ne', add_sub_cancel]

/-- A pair of admissible values is exactly realized by one member. -/
theorem realize (hn : 1 ≤ n) (K : RawBox n) {e o t : ℝ}
    (he : |e - (part n 0 K.lower K.upper).value t| ≤ (part n 0 K.lower K.upper).radius t)
    (ho : |o - (part n 1 K.lower K.upper).value t| ≤ (part n 1 K.lower K.upper).radius t) :
    ∃ a, K.Contains a ∧ (evenAxis a).eval t = e ∧ (oddAxis a).eval t = o := by
  obtain ⟨u, hu, hu'⟩ := displacement he
  obtain ⟨v, hv, hv'⟩ := displacement ho
  exact ⟨_, point_mem K hu hv,
    (point_eval hn (p := 0) (by decide) K u v t).trans hu',
    (point_eval hn (p := 1) (by decide) K u v t).trans hv'⟩

end

end SPR.General.Split
