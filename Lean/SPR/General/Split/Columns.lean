import SPR.General.Split.Bands
import SPR.General.Witness.Robust

/-!
# Physical tests and the two column systems

Strict column sums on two interval selections exclude every nonzero
weak numerator on the original box. The converse uses finite tests of
actual corner polynomials, including the unnormalized leading term.
-/

namespace SPR.General.Split

open Polynomial WideBoxes RadiusBound

noncomputable section

variable {n r p : ℕ} {K : RawBox n} {G : Grid ℝ (n - 2) r}

/-- The original moment of each monomial in the physical axis units. -/
theorem axis_moment (hp : p ≤ 1) (a : ℝ[X]) (w : ℝ) (j : ℕ) :
    moment a w (2*j+p) = (w^2)^p * (-(w^2))^j * (axisPoly p a).eval (w^2) := by
  rw [moment, momentValue, pow_add, pow_mul, axis_pow_two, ← Complex.ofReal_neg,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  interval_cases p
  · simp only [pow_zero, mul_one, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, one_mul, axis, value_evenAxis]
    rfl
  · simp only [pow_one, axis, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, value_oddAxis]
    change _ = w^2 * (-(w^2))^j * (oddAxis a).eval (w^2)
    ring

/-- Each parity of a finite list of polynomial tests gives a column system. -/
theorem columns_eq (G : Grid ℝ (n - 2) r) (hp : p ≤ 1)
    (a : Fin r → ℝ[X]) (w : Fin r → ℝ) (he : ∀ i, G.t i = w i ^ 2)
    (j : Fin (length n p)) :
    column G p (fun i ↦ (axisPoly p (a i)).eval (G.t i)) j =
      ∑ i, G.weight i * moment (a i) (w i) (power n p j) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [power, axis_moment hp, he, mul_assoc]

/-- Strict signs at all internal separators on one parity. -/
def Separated (G : Grid ℝ (n - 2) r) (K : RawBox n) (p : ℕ) : Prop :=
  ∀ k, 0 < gap G p (part n p K.lower K.upper) k

theorem of_rows (hn : 1 ≤ n) (hd : Separated G K 0 ∧ Separated G K 1)
    (a : Fin r → ℝ[X]) (ha : ∀ i, K.Contains (a i)) (w : Fin r → ℝ)
    (he : ∀ i, G.t i = w i ^ 2)
    (hc : ∀ j : Fin (n + 1), (∑ i, G.weight i * moment (a i) (w i) j) < 0) :
    StrictBoth G K := by
  have ht (i) : 0 ≤ G.t i := (sq_nonneg _).trans_eq (he i).symm
  have h (p) (hp : p ≤ 1) (hs : Separated G K p) :
      StrictFits G p (part n p K.lower K.upper) :=
    ⟨fun _ ↦ K.positive _, fun _ ↦ div_nonneg (sub_nonneg.mpr (K.ordered _)) (by norm_num),
      hs, _, fun i ↦ in_interval hn hp (ha i) (ht i), fun j ↦
      (columns_eq G hp a w he j).trans_lt (hc _)⟩
  exact ⟨h 0 zero_le_one hd.1, h 1 le_rfl hd.2⟩

/-- A feasible selection manufactures finite physical rows at the same
frequencies, using one actual denominator per row for both parities. -/
theorem StrictBoth.rows (hf : StrictBoth G K) (hn : 1 ≤ n) (ht : ∀ i, 0 < G.t i) :
    ∃ a : Fin r → ℝ[X], (∀ i, K.Contains (a i)) ∧
      ∀ j : Fin (n + 1), (∑ i, G.weight i * moment (a i) (Real.sqrt (G.t i)) j) < 0 := by
  obtain ⟨⟨_, _, _, e, he, ce⟩, ⟨_, _, _, o, ho, co⟩⟩ := hf
  choose a ha hE hO using fun i ↦ realize hn K (he i) (ho i)
  have heq (i) : G.t i = Real.sqrt (G.t i) ^ 2 := (Real.sq_sqrt (ht i).le).symm
  refine ⟨a, ha, each_power ?_ ?_⟩
  · intro j
    rw [← columns_eq G zero_le_one a _ heq j]
    exact (show column G 0 (fun i ↦ (evenAxis (a i)).eval (G.t i)) j < 0 by
      simpa only [hE] using ce j)
  · intro j
    rw [← columns_eq G le_rfl a _ heq j]
    exact (show column G 1 (fun i ↦ (oddAxis (a i)).eval (G.t i)) j < 0 by
      simpa only [hO] using co j)

/-- Strictly negative columns on actual rows rule out every nonzero
weak direction of degree at most n. -/
theorem tests_of_negative (hs : K.Stable) {a : Fin r → ℝ[X]} {w u : Fin r → ℝ}
    (ha : ∀ i, K.Contains (a i)) (hu : ∀ i, 0 ≤ u i)
    (hc : ∀ j : Fin (n + 1), (∑ i, u i * moment (a i) (w i) j) < 0) :
    K.NegativeTests := by
  intro b hb hd
  by_contra! hno
  have hn := Witness.weak_coefficients hs hd hno
  let j : Fin (n + 1) := ⟨b.natDegree, Nat.lt_succ_of_le hd⟩
  have hj : 0 < b.coeff j := (hn _).lt_of_ne (leadingCoeff_ne_zero.mpr hb).symm
  have hl : (∑ k : Fin (n + 1), b.coeff k * ∑ i, u i * moment (a i) (w i) k) < 0 := by
    apply Finset.sum_neg' (fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hn _) (hc k).le)
    exact ⟨j, Finset.mem_univ _, mul_neg_of_pos_of_neg hj (hc j)⟩
  apply hl.not_ge
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  have hh := hno _ (ha i) (w i)
  rw [pairing_eq_sum_moments _ _ hd] at hh
  have hv := mul_nonneg (hu i) hh
  rw [Finset.mul_sum] at hv
  exact hv.trans_eq (Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _)

theorem StrictBoth.negative (hf : StrictBoth G K) (hn : 1 ≤ n)
    (hg : G.Regular) (hs : K.Stable) : K.NegativeTests := by
  obtain ⟨a, ha, hc⟩ := hf.rows hn hg.2.2.1
  exact tests_of_negative hs ha (fun i ↦ (hg.2.2.2 i).le) hc

end

end SPR.General.Split
